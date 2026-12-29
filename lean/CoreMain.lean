/-
Copyright (c) 2026 Xueliang Zhong.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CoreFormat
import Lean.Data.Json
import Lean.Util.Path
import Lean.Message

/-!
Both ends of the core round trip; Emacs sits in between.

    tel-core export MODE MODULE PREFIX SHARD SHARDS    > lines
    tel-core import MODE MODULE PREFIX SHARD SHARDS    < lines

`MODE` is `isolated` (theorems only, each checked against the original
environment) or `rebuild` (all declarations, starting from nothing).
`MODULE` is imported; theorems count if their module starts with `PREFIX`.
Every `SHARDS`-th theorem, starting at `SHARD`, is processed.

    tel-core kernel MODULE    < lines

adds the declarations to `MODULE` and says whether the kernel accepts them.
-/

open Lean Tel.Core

structure Selection where
  env : Environment
  pre : Name
  shard : Nat
  shards : Nat

def Selection.contains (s : Selection) (n : Name) : Bool :=
  match s.env.getModuleIdxFor? n with
  | some i => s.pre.isPrefixOf s.env.header.moduleNames[i.toNat]!
  | none => false

/-- Unsafe and partial declarations have no logical content. -/
def skipped (c : ConstantInfo) : Bool := c.isUnsafe || c.isPartial

/-- Every constant of the environment, in import order. -/
def Selection.forConstants (s : Selection) (f : ConstantInfo → IO Unit) : IO Unit := do
  for data in s.env.header.moduleData do
    for c in data.constants do
      unless skipped c do f c

/-- The theorems this shard is responsible for. -/
def Selection.theorems (s : Selection) : IO (Array TheoremVal) := do
  let out ← IO.mkRef #[]
  let i ← IO.mkRef 0
  let seen ← IO.mkRef ({} : NameSet)
  s.forConstants fun c => do
    let .thmInfo t := c | return
    unless s.contains t.name do return
    -- A private theorem can be stored by two modules.
    if (← seen.get).contains t.name then return
    seen.modify (·.insert t.name)
    if (← i.get) % s.shards == s.shard then out.modify (·.push t)
    i.modify (· + 1)
  out.get

/-! ### Export -/

/-- Visit what `roots` need before the roots themselves. -/
partial def inOrder (env : Environment) (visitDecl : ConstantInfo → IO Unit)
    (done : IO.Ref NameSet) (root : ConstantInfo) : IO Unit := do
  let info := match root with
    | .ctorInfo c => (env.find? c.induct).getD root
    | .recInfo r => (env.find? r.getMajorInduct).getD root
    | _ => root
  if (← done.get).contains info.name then return
  let need (n : Name) : IO Unit := do
    if let some c := env.find? n then inOrder env visitDecl done c
  match info with
  | .inductInfo i =>
    for n in i.all do done.modify (·.insert n)
    for n in i.all do
      if let some (.inductInfo t) := env.find? n then
        for c in t.type.getUsedConstants do need c
        for c in t.ctors do
          if let some c := env.find? c then for d in c.type.getUsedConstants do need d
    visitDecl info
  | .quotInfo _ =>
    for n in [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] do done.modify (·.insert n)
    need ``Eq
    visitDecl info
  | _ =>
    done.modify (·.insert info.name)
    for c in info.getUsedConstantsAsSet do need c
    -- The kernel evaluates literals with these.
    visitDecl info

def exportLines (s : Selection) (mode : String) : IO Unit := do
  let out ← IO.getStdout
  let print (c : ConstantInfo) : IO Unit := out.putStrLn (declToString (s.env.find? ·) c)
  if mode == "isolated" then
    for t in ← s.theorems do print (.thmInfo t)
  else
    let done ← IO.mkRef {}
    -- Literals and `Nat` arithmetic refer to these without naming them.
    for n in [``Nat, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.gcd,
              ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft,
              ``Nat.shiftRight, ``Nat.pow, ``Nat.log2, ``String, ``String.ofList, ``Char.ofNat] do
      if let some c := s.env.find? n then inOrder s.env print done c
    s.forConstants fun c => do
      if s.contains c.name then inOrder s.env print done c
  out.flush

/-! ### Import -/

partial def stripMData (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ e => some (stripMData e)
    | _ => none

def sameExpr (a b : Expr) : Bool := a == b || stripMData a == stripMData b

/-- The axioms that `roots` depend on. -/
partial def axiomsOf (find : Name → Option ConstantInfo) (roots : NameSet) : NameSet :=
  let rec visit (n : Name) : StateM (NameSet × NameSet) Unit := do
    if (← get).1.contains n then return
    modify fun (seen, axs) => (seen.insert n, axs)
    let some info := find n | return
    if info matches .axiomInfo _ then modify fun (seen, axs) => (seen, axs.insert n)
    for c in info.getUsedConstantsAsSet do visit c
    if let .inductInfo i := info then i.ctors.forM visit
  ((roots.toList.forM visit).run ({}, {})).2.2

def usedBy (t : TheoremVal) : NameSet := (ConstantInfo.thmInfo t).getUsedConstantsAsSet

structure Failure where
  name : Name
  category : String
  detail : String

abbrev Check := ExceptT (String × String) IO

def failWith (category detail : String) : Check α := throw (category, detail)

/-- Rules 1, 3 and 4 of the design, for a theorem `new` that came back. -/
def compareTheorem (env : Environment) (old new : TheoremVal) : Check Unit := do
  unless new.levelParams == old.levelParams && sameExpr new.type old.type do
    failWith "statement" "the statement differs from the original"
  let oldUsed := usedBy old
  let newUsed := usedBy new
  if newUsed.contains old.name then
    failWith "self-reference" "the proof refers to the original theorem"
  -- The same constants depend on the same axioms.
  unless newUsed.all oldUsed.contains do
    let allowed := axiomsOf (env.find? ·) oldUsed
    for a in axiomsOf (env.find? ·) newUsed do
      unless allowed.contains a do failWith "axioms" s!"uses the axiom {a}"

def kernelAdd (env : Kernel.Environment) (d : Declaration) : Check Kernel.Environment := do
  match env.addDeclCore 0 0 d (cancelTk? := none) with
  | .ok env => return env
  | .error (.unknownConstant _ n) => failWith "dependency" s!"needs {n}, which is not available"
  | .error e => failWith "kernel" (← (e.toMessageData {}).toString)

/-- Read a line; the empty string marks the end of the input. -/
def parseLine (symbols : IO.Ref Symbols) (line : String) : IO (Except String Declaration) := do
  match parse line.toUTF8 (← symbols.modifyGet fun s => (s, {})) with
  | .error e => return .error e
  | .ok (o, s) =>
    symbols.set s
    if let .list #[.sym "core-error" _, _, .str message] := o then
      return .error s!"Emacs: {message}"
    return toDeclaration o

def forLines (f : String → IO Unit) : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    f line

def report (mode : String) (total others : Nat) (failures : Array Failure) : IO Unit :=
  IO.println <| Json.compress <| .mkObj [
    ("lean", Lean.versionString), ("mode", mode), ("total", total),
    ("other", others), ("pass", total - failures.size),
    ("failures", .arr <| failures.map fun f => .mkObj [
      ("name", f.name.toString), ("category", f.category), ("detail", f.detail)])]

def importLines (s : Selection) (mode : String) : IO Unit := do
  let originals ← s.theorems
  let mut wanted : Std.HashMap Name TheoremVal := {}
  for t in originals do wanted := wanted.insert t.name t
  let verdicts ← IO.mkRef ({} : Std.HashMap Name (Option (String × String)))
  let broken ← IO.mkRef (#[] : Array Failure)
  let start ← if mode == "isolated" then pure s.env else mkEmptyEnvironment
  let kernel ← IO.mkRef start.toKernelEnv
  let others ← IO.mkRef 0
  let symbols ← IO.mkRef {}
  forLines fun line => do
    match ← parseLine symbols line with
    | .error e => broken.modify (·.push ⟨.anonymous, "format", e⟩)
    | .ok d =>
      let result ← ExceptT.run do
        if mode == "isolated" then
          let .thmDecl new := d | failWith "format" "not a theorem"
          let some old := wanted[new.name]? | failWith "format" "not a selected theorem"
          compareTheorem s.env old new
          let name := `Tel.RoundTrip ++ new.name
          discard <| kernelAdd (← kernel.get) (.thmDecl { new with name, all := [name] })
        else
          kernel.set (← kernelAdd (← kernel.get) d)
          if let .thmDecl new := d then
            if let some old := wanted[new.name]? then compareTheorem s.env old new
      let failure := match result with | .ok _ => none | .error e => some e
      for n in declNames d do
        if wanted.contains n then verdicts.modify (·.insert n failure)
        else
          others.modify (· + 1)
          if let some (category, detail) := failure then
            broken.modify (·.push ⟨n, category, detail⟩)
  let mut failures := #[]
  let verdicts ← verdicts.get
  for t in originals do
    match verdicts[t.name]? with
    | some none => pure ()
    | some (some (category, detail)) => failures := failures.push ⟨t.name, category, detail⟩
    | none => failures := failures.push ⟨t.name, "missing", "did not come back"⟩
  let mut broken ← broken.get
  if mode != "isolated" then
    -- A statement means the same only if the definitions below it do.
    let rebuilt ← kernel.get
    let differs ← IO.mkRef #[]
    s.forConstants fun c => do
      let some new := rebuilt.find? c.name | return
      let same := new.levelParams == c.levelParams && sameExpr new.type c.type &&
        match c, new with
        | .thmInfo _, .thmInfo _ | .axiomInfo _, .axiomInfo _ | .quotInfo _, .quotInfo _ => true
        | .defnInfo a, .defnInfo b => sameExpr a.value b.value
        | .opaqueInfo a, .opaqueInfo b => sameExpr a.value b.value
        | .inductInfo a, .inductInfo b =>
          a.ctors == b.ctors && a.numParams == b.numParams && a.numIndices == b.numIndices
        | .ctorInfo a, .ctorInfo b => a.cidx == b.cidx && a.numFields == b.numFields
        | .recInfo a, .recInfo b => a.k == b.k && a.rules.length == b.rules.length &&
          (a.rules.zip b.rules).all fun (x, y) => x.ctor == y.ctor && sameExpr x.rhs y.rhs
        | _, _ => false
      unless same do
        differs.modify (·.push ⟨c.name, "definition", "differs from the original"⟩)
    broken := broken ++ (← differs.get)
  report mode originals.size (← others.get) failures
  for f in broken do
    IO.println <| Json.compress <| .mkObj [("broken", .mkObj [
      ("name", f.name.toString), ("category", f.category), ("detail", f.detail)])]

def load (module : Name) : IO Environment := do
  initSearchPath (← findSysroot)
  importModules #[{ module }] {}

def main (args : List String) : IO UInt32 := do
  match args with
  | ["kernel", module] =>
    let mut env := (← load module.toName).toKernelEnv
    let stdin ← IO.getStdin
    let symbols ← IO.mkRef {}
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      let parsed ← parseLine symbols line
      let result ← ExceptT.run (m := IO) do
        match parsed with
        | .error e => failWith "format" e
        | .ok d => kernelAdd env d
      match result with
      | .ok env' => env := env'; IO.println "ok"
      | .error (category, detail) =>
        IO.println s!"{category}: {detail.replace "\n" " "}"
    return 0
  | [command, mode, module, pre, shard, shards] =>
    let (some shard, some shards) := (shard.toNat?, shards.toNat?)
      | IO.eprintln "malformed shard"; return 2
    let s : Selection := { env := ← load module.toName, pre := pre.toName, shard, shards }
    match command with
    | "export" => exportLines s mode; return 0
    | "import" => importLines s mode; return 0
    | _ => IO.eprintln s!"unknown command {command}"; return 2
  | _ => IO.eprintln "usage: tel-core COMMAND ARGS"; return 2
