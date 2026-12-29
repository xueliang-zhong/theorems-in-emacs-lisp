/-
Copyright (c) 2026 Xueliang Zhong.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Environment
import Lean.Declaration
import Lean.Util.FoldConsts

/-!
The text form of the core layer: one s-expression per line that Emacs can
`read`. Repeated subterms are written once, as `#N=(...)`, and then as `#N#`,
which Emacs turns into shared structure.

    (var I) (sort L) (const NAME L...) (app F A) (lam X T B) (pi X T B)
    (let X T V B) (have X T V B) (lit NAT-OR-STRING) (proj STRUCT I E)

A level is a number, a parameter, or `(succ L)`, `(max L L)`, `(imax L L)`.
-/

open Lean

namespace Tel.Core

/-! ### Names

A name is one Lisp symbol. Components are separated by dots; a numeric
component `n` is `%n`, and a character that Lisp could misread is `%{HEX}`. -/

/-- Symbols with a meaning in the format, or to the Lisp reader. -/
def reserved : List String :=
  ["nil", "t", "quote", "function", "var", "sort", "const", "app", "lam", "pi", "let",
   "have", "lit", "proj", "succ", "max", "imax"]

def hexChar (c : Char) : String :=
  "%{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}"

def needsEscape (c : Char) : Bool :=
  if c.toNat < 128 then !(c.isAlphanum || "_-+*/<>=!$&^~:|@".contains c)
  -- Lisp treats these as white space or as confusable quotes.
  else [0xA0, 0x2018, 0x2019, 0x201B, 0x201C, 0x201D, 0x201F, 0x301E, 0xFF02, 0xFF07].contains
    c.toNat

def encodeName (n : Name) : String :=
  let component : Name → String
    | .str _ "" => "%e"
    | .str _ s => s.foldl (fun acc c => if needsEscape c then acc ++ hexChar c else acc.push c) ""
    | .num _ i => s!"%{i}"
    | .anonymous => ""
  let rec go : Name → List String → List String
    | .anonymous, acc => acc
    | n@(.str p _), acc | n@(.num p _), acc => go p (component n :: acc)
  let s := if n.isAnonymous then "%a" else ".".intercalate (go n [])
  match s.toList with
  | c :: cs =>
    if reserved.contains s || c.isDigit || c == '+' || c == '-' then hexChar c ++ String.ofList cs
    else s
  | [] => s

partial def decodeChars (cs : List Char) (acc : String := "") : Except String String :=
  match cs with
  | [] => .ok acc
  | '%' :: '{' :: cs =>
    let digits := cs.takeWhile (· != '}')
    let value := digits.foldl (init := 0) fun v d =>
      v * 16 + (if d.isDigit then d.toNat - '0'.toNat else d.toNat - 'a'.toNat + 10)
    decodeChars (cs.drop (digits.length + 1)) (acc.push (Char.ofNat value))
  | '%' :: _ => .error "malformed name"
  | c :: cs => decodeChars cs (acc.push c)

def decodeComponent (p : Name) (s : String) : Except String Name :=
  match s.toList with
  | ['%', 'e'] => .ok (.str p "")
  | '%' :: d :: ds =>
    if d.isDigit then
      match (String.ofList (d :: ds)).toNat? with
      | some n => .ok (.num p n)
      | none => .error s!"malformed name component {s}"
    else return .str p (← decodeChars s.toList)
  | cs => return .str p (← decodeChars cs)

def decodeName (s : String) : Except String Name :=
  if s == "%a" then .ok .anonymous
  else (s.splitOn ".").foldlM decodeComponent .anonymous

/-! ### Printing -/

partial def printLevel (l : Level) : String :=
  match l.toNat with
  | some n => toString n
  | none => match l with
    | .succ l => s!"(succ {printLevel l})"
    | .max a b => s!"(max {printLevel a} {printLevel b})"
    | .imax a b => s!"(imax {printLevel a} {printLevel b})"
    | .param n => encodeName n
    | .zero => "0"
    | .mvar _ => "%unassigned"

def printString (s : String) : String :=
  (s.foldl (init := "\"") fun acc c =>
    if c == '"' || c == '\\' then (acc.push '\\').push c
    else if c == '\n' then acc ++ "\\n"
    else acc.push c).push '"'

structure PrintState where
  /-- How often each compound subterm is referred to, by address. -/
  count : Std.HashMap USize Nat := {}
  label : Std.HashMap USize Nat := {}
  names : Std.HashMap Name String := {}
  out : String := ""

abbrev PrintM := StateM PrintState

def isLeaf : Expr → Bool
  | .bvar _ | .sort _ | .const .. | .lit _ => true
  | _ => false

unsafe def countShared (e : Expr) : PrintM Unit := do
  match e with
  | .mdata _ e => countShared e
  | _ =>
    if isLeaf e then return
    let key := ptrAddrUnsafe e
    let n := (← get).count.getD key 0
    modify fun s => { s with count := s.count.insert key (n + 1) }
    if n > 0 then return
    match e with
    | .app f a => countShared f; countShared a
    | .lam _ t b _ | .forallE _ t b _ => countShared t; countShared b
    | .letE _ t v b _ => countShared t; countShared v; countShared b
    | .proj _ _ e => countShared e
    | _ => return

def put (s : String) : PrintM Unit := modify fun st => { st with out := st.out ++ s }

def putName (n : Name) : PrintM Unit := do
  match (← get).names[n]? with
  | some s => put s
  | none =>
    let s := encodeName n
    modify fun st => { st with names := st.names.insert n s }
    put s

unsafe def printExpr (e : Expr) : PrintM Unit := do
  match e with
  | .mdata _ e => printExpr e
  | .bvar i => put s!"(var {i})"
  | .sort l => put s!"(sort {printLevel l})"
  | .const n ls => do
    put "(const "; putName n
    for l in ls do put (" " ++ printLevel l)
    put ")"
  | .lit (.natVal n) => put s!"(lit {n})"
  | .lit (.strVal s) => put s!"(lit {printString s})"
  | _ =>
    let key := ptrAddrUnsafe e
    if (← get).count.getD key 0 > 1 then
      if let some n := (← get).label[key]? then
        put s!"#{n}#"
        return
      let n := (← get).label.size + 1
      modify fun st => { st with label := st.label.insert key n }
      put s!"#{n}="
    match e with
    | .app f a => put "(app "; printExpr f; put " "; printExpr a
    | .lam n t b _ => binder "(lam " n t b
    | .forallE n t b _ => binder "(pi " n t b
    | .letE n t v b nondep =>
      put (if nondep then "(have " else "(let "); putName n; put " "
      printExpr t; put " "; printExpr v; put " "; printExpr b
    | .proj n i e => put "(proj "; putName n; put s!" {i} "; printExpr e
    | _ => put "(unsupported"
    put ")"
where
  binder (head : String) (n : Name) (t b : Expr) : PrintM Unit := do
    put head; putName n; put " "; printExpr t; put " "; printExpr b

def putLevels (levels : List Name) : PrintM Unit :=
  put (" :levels (" ++ " ".intercalate (levels.map encodeName) ++ ")")

def printHead (kind : String) (n : Name) (levels : List Name) : PrintM Unit := do
  put s!"({kind} "; putName n; putLevels levels

unsafe def printTerms (terms : List (String × Expr)) : PrintM Unit := do
  for (_, e) in terms do countShared e
  for (key, e) in terms do put s!" {key} "; printExpr e

/-- Print the declaration that introduces `info`. Inductive types that are
declared together are printed together, for the first of them. -/
unsafe def printDecl (find : Name → Option ConstantInfo) (info : ConstantInfo) : PrintM Unit := do
  let ls := info.levelParams
  match info with
  | .axiomInfo i => printHead "core-axiom" i.name ls; printTerms [(":type", i.type)]
  | .thmInfo i =>
    printHead "core-theorem" i.name ls; printTerms [(":type", i.type), (":value", i.value)]
  | .opaqueInfo i =>
    printHead "core-opaque" i.name ls; printTerms [(":type", i.type), (":value", i.value)]
  | .defnInfo i =>
    printHead "core-def" i.name ls; printTerms [(":type", i.type), (":value", i.value)]
    put <| match i.hints with
      | .opaque => " :hints opaque"
      | .abbrev => " :hints abbrev"
      | .regular n => s!" :hints {n}"
  | .quotInfo _ => put "(core-quot"
  | .inductInfo i =>
    put "(core-inductive"; putLevels ls; put s!" :params {i.numParams} :types ("
    let types := i.all.filterMap fun n => match find n with
      | some (.inductInfo t) => some (t.name, t.type, t.ctors.filterMap fun c =>
          (find c).map fun c => (c.name, c.type))
      | _ => none
    for (_, t, cs) in types do
      countShared t
      for (_, c) in cs do countShared c
    for (n, t, cs) in types do
      put "("; putName n; put " "; printExpr t
      for (c, t) in cs do put " ("; putName c; put " "; printExpr t; put ")"
      put ")"
    put ")"
  | .ctorInfo _ | .recInfo _ => put "(core-derived"
  put ")"

unsafe def declToStringImpl (find : Name → Option ConstantInfo) (info : ConstantInfo) : String :=
  (printDecl find info |>.run {}).2.out

/-- The line for the declaration that introduces `info`. -/
@[implemented_by declToStringImpl]
opaque declToString (find : Name → Option ConstantInfo) (info : ConstantInfo) : String

/-! ### Parsing

An explicit stack of open lists, so that depth is limited by memory only. -/

inductive Obj where
  | nat (n : Nat)
  | str (s : String)
  /-- A symbol, with the name it stands for. -/
  | sym (s : String) (name : Name)
  | expr (e : Expr)
  | level (l : Level)
  | list (items : Array Obj)
  deriving Inhabited

abbrev ParseM := Except String

def Obj.toLevel : Obj → ParseM Level
  | .nat n => .ok (Level.ofNat n)
  | .sym _ n => .ok (.param n)
  | .level l => .ok l
  | _ => .error "expected a level"

def Obj.toExpr : Obj → ParseM Expr
  | .expr e => .ok e
  | _ => .error "expected a term"

def Obj.toName : Obj → ParseM Name
  | .sym _ n => .ok n
  | _ => .error "expected a name"

def Obj.toList : Obj → ParseM (List Obj)
  | .list xs => .ok xs.toList
  | .sym "nil" _ => .ok []
  | _ => .error "expected a list"

/-- Interpret a closed list; anything that is not a term or level stays a list. -/
def close (items : Array Obj) : ParseM Obj := do
  let binder (mk : Name → Expr → Expr → BinderInfo → Expr) (x t b : Obj) : ParseM Obj :=
    return .expr (mk (← x.toName) (← t.toExpr) (← b.toExpr) .default)
  match items.toList with
  | [.sym "app" _, f, a] => return .expr (.app (← f.toExpr) (← a.toExpr))
  | .sym "const" _ :: n :: ls => return .expr (.const (← n.toName) (← ls.mapM Obj.toLevel))
  | [.sym "var" _, .nat i] => return .expr (.bvar i)
  | [.sym "lam" _, x, t, b] => binder .lam x t b
  | [.sym "pi" _, x, t, b] => binder .forallE x t b
  | [.sym "sort" _, l] => return .expr (.sort (← l.toLevel))
  | [.sym "lit" _, .nat n] => return .expr (.lit (.natVal n))
  | [.sym "lit" _, .str s] => return .expr (.lit (.strVal s))
  | [.sym "proj" _, s, .nat i, e] => return .expr (.proj (← s.toName) i (← e.toExpr))
  | [.sym "let" _, x, t, v, b] =>
    return .expr (.letE (← x.toName) (← t.toExpr) (← v.toExpr) (← b.toExpr) false)
  | [.sym "have" _, x, t, v, b] =>
    return .expr (.letE (← x.toName) (← t.toExpr) (← v.toExpr) (← b.toExpr) true)
  | [.sym "succ" _, l] => return .level (.succ (← l.toLevel))
  | [.sym "max" _, a, b] => return .level (.max (← a.toLevel) (← b.toLevel))
  | [.sym "imax" _, a, b] => return .level (.imax (← a.toLevel) (← b.toLevel))
  | .sym s _ :: _ => if reserved.contains s then throw s!"malformed ({s} ...)" else return .list items
  | _ => return .list items

/-- Symbols seen so far. Decoding a name is slow, and most names recur. -/
abbrev Symbols := Std.HashMap String Obj

structure Frame where
  label : Option Nat
  items : Array Obj := #[]

partial def parse (input : ByteArray) (symbols : Symbols := {}) : ParseM (Obj × Symbols) := do
  let size := input.size
  let isSpace (b : UInt8) := b == 32 || b == 10
  let isEnd (b : UInt8) := isSpace b || b == 40 || b == 41 || b == 34
  let text (start stop : Nat) : ParseM String :=
    match String.fromUTF8? (input.extract start stop) with
    | some s => .ok s
    | none => .error "invalid UTF-8"
  let rec atomEnd (i : Nat) : Nat :=
    if i < size && !isEnd input[i]! then atomEnd (if input[i]! == 92 then i + 2 else i + 1) else i
  let rec number (i acc : Nat) : Nat × Nat :=
    if i < size && 48 ≤ input[i]! && input[i]! ≤ 57 then
      number (i + 1) (acc * 10 + (input[i]!.toNat - 48))
    else (i, acc)
  let rec stringEnd (i : Nat) (acc : ByteArray) : ParseM (Nat × ByteArray) :=
    if i ≥ size then .error "unterminated string"
    else match input[i]! with
      | 34 => .ok (i + 1, acc)
      | 92 => match input[i + 1]! with
        | 110 => stringEnd (i + 2) (acc.push 10)
        | 102 => stringEnd (i + 2) (acc.push 12)
        | c => stringEnd (i + 2) (acc.push c)
      | c => stringEnd (i + 1) (acc.push c)
  let rec loop (i : Nat) (label : Option Nat) (stack : List Frame)
      (labels : Std.HashMap Nat Obj) (symbols : Symbols) : ParseM (Obj × Symbols) := do
    if i ≥ size then throw "unexpected end of input"
    let done (i : Nat) (o : Obj) (label : Option Nat) (stack : List Frame)
        (symbols : Symbols := symbols) : ParseM (Obj × Symbols) :=
      let labels := match label with | some n => labels.insert n o | none => labels
      match stack with
      | [] => .ok (o, symbols)
      | f :: fs => loop i none ({ f with items := f.items.push o } :: fs) labels symbols
    match input[i]! with
    | 32 | 10 => loop (i + 1) label stack labels symbols
    | 40 => loop (i + 1) none ({ label } :: stack) labels symbols
    | 41 => match stack with
      | [] => throw "unbalanced parenthesis"
      | f :: fs => done (i + 1) (← close f.items) f.label fs
    | 34 =>
      let (j, bytes) ← stringEnd (i + 1) .empty
      match String.fromUTF8? bytes with
      | some s => done j (.str s) label stack
      | none => throw "invalid UTF-8"
    | 35 =>
      let (j, n) := number (i + 1) 0
      match input[j]! with
      | 61 => loop (j + 1) (some n) stack labels symbols
      | 35 => match labels[n]? with
        | some o => done (j + 1) o label stack
        | none => throw s!"undefined label {n}"
      | _ => throw "malformed label"
    | b =>
      let j := atomEnd i
      if 48 ≤ b && b ≤ 57 then
        let (k, n) := number i 0
        unless k == j do throw "malformed number"
        done j (.nat n) label stack
      else
        let raw ← text i j
        match symbols[raw]? with
        | some o => done j o label stack
        | none =>
          -- Emacs puts a backslash before characters it finds confusing.
          let s := raw.replace "\\" ""
          let o := .sym s (← decodeName s)
          done j o label stack (symbols.insert raw o)
  loop 0 none [] {} symbols

/-! ### Declarations -/

def field (items : List Obj) (key : String) : ParseM Obj :=
  match items with
  | .sym k _ :: v :: rest => if k == key then .ok v else field rest key
  | _ => .error s!"missing {key}"

def toDeclaration (o : Obj) : ParseM Declaration := do
  let levels (rest : List Obj) : ParseM (List Name) := do
    (← (← field rest ":levels").toList).mapM Obj.toName
  match ← o.toList with
  | [.sym "core-quot" _] => return .quotDecl
  | .sym "core-inductive" _ :: rest =>
    let .nat params ← field rest ":params" | throw "malformed :params"
    let types ← (← (← field rest ":types").toList).mapM fun t => do
      let n :: type :: ctors ← t.toList | throw "malformed inductive type"
      let ctors ← ctors.mapM fun c => do
        let [n, type] ← c.toList | throw "malformed constructor"
        return { name := ← n.toName, type := ← type.toExpr : Constructor }
      return { name := ← n.toName, type := ← type.toExpr, ctors : InductiveType }
    return .inductDecl (← levels rest) params types false
  | .sym kind _ :: n :: rest =>
    let name ← n.toName
    let levelParams ← levels rest
    let type ← (← field rest ":type").toExpr
    let value : ParseM Expr := do (← field rest ":value").toExpr
    match kind with
    | "core-axiom" => return .axiomDecl { name, levelParams, type, isUnsafe := false }
    | "core-theorem" => return .thmDecl { name, levelParams, type, value := ← value }
    | "core-opaque" =>
      return .opaqueDecl { name, levelParams, type, value := ← value, isUnsafe := false }
    | "core-def" =>
      let hints ← match ← field rest ":hints" with
        | .sym "opaque" _ => pure .opaque
        | .sym "abbrev" _ => pure .abbrev
        | .nat n => pure (.regular n.toUInt32)
        | _ => throw "malformed :hints"
      return .defnDecl { name, levelParams, type, value := ← value, hints, safety := .safe }
    | _ => throw s!"unknown declaration {kind}"
  | _ => throw "malformed declaration"

/-- The names `d` declares, not counting constructors and recursors. -/
def declNames : Declaration → List Name
  | .axiomDecl v => [v.name]
  | .thmDecl v => [v.name]
  | .opaqueDecl v => [v.name]
  | .defnDecl v => [v.name]
  | .quotDecl => [`Quot]
  | .inductDecl _ _ ts _ => ts.map (·.name)
  | .mutualDefnDecl vs => vs.map (·.name)

end Tel.Core
