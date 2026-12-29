/-
Copyright (c) 2026 Xueliang Zhong.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Replay
import Lean.Data.Json

/-!
Checks a compiled file without trusting the proof text in it.

    tel-verify VERSION NAMESPACE MAIN-DIR REF-DIR < names

`MAIN-DIR/TelFile.olean` is the generated file. `REF-DIR/TelFile.olean` is the
same file with every proof replaced by `sorry`. For each theorem name on
standard input this prints one JSON object. The checks are:

* every constant is replayed through the kernel in a fresh environment, so
  that options or metaprograms in a proof cannot skip type checking;
* every declaration of the reference exists unchanged in the main file, so
  that a proof cannot alter what a statement means;
* the axioms of each theorem are listed.
-/

open Lean

structure Loaded where
  env : Environment
  /-- The constants the file itself declares. -/
  own : Std.HashMap Name ConstantInfo
  imports : Array Import

def load (dir : String) (searchPath : SearchPath) : IO Loaded := do
  searchPathRef.set (System.FilePath.mk dir :: searchPath)
  let env ← importModules #[{ module := `TelFile }] {}
  let some idx := env.getModuleIdx? `TelFile | throw <| .userError "TelFile is not loaded"
  let data := env.header.moduleData[idx.toNat]!
  let own := data.constNames.zip data.constants |>.foldl (init := {}) fun m (n, c) => m.insert n c
  return { env, own, imports := data.imports }

partial def axiomsOf (env : Kernel.Environment) (root : Name) : Array Name :=
  let rec visit (n : Name) : StateM (NameSet × Array Name) Unit := do
    if (← get).1.contains n then return
    modify fun (seen, axs) => (seen.insert n, axs)
    let some info := env.find? n | return
    if info matches .axiomInfo _ then modify fun (seen, axs) => (seen, axs.push n)
    for c in info.getUsedConstantsAsSet do visit c
    if let .inductInfo i := info then i.ctors.forM visit
  (visit root |>.run ({}, #[])).2.2

/-- Whether the main file's `new` means the same as the reference's `ref`. -/
def unchanged (ref new : ConstantInfo) : Bool :=
  ref.levelParams == new.levelParams && ref.type == new.type &&
  match ref, new with
  | .thmInfo _, .thmInfo _ => true
  | .defnInfo a, .defnInfo b => a.value == b.value
  | .opaqueInfo a, .opaqueInfo b => a.value == b.value
  | .inductInfo a, .inductInfo b => a.ctors == b.ctors
  | .ctorInfo _, .ctorInfo _ | .recInfo _, .recInfo _
  | .axiomInfo _, .axiomInfo _ | .quotInfo _, .quotInfo _ => true
  | _, _ => false

def report (name : String) (problem : Option String) (axioms : Array Name) : IO Unit :=
  IO.println <| Json.compress <| .mkObj [
    ("name", name),
    ("problem", problem.elim .null .str),
    ("axioms", .arr <| axioms.map fun a => .str (a.toString (escape := false)))]

def main (args : List String) : IO UInt32 := do
  let [version, space, mainDir, refDir] := args
    | IO.eprintln "usage: tel-verify VERSION NAMESPACE MAIN-DIR REF-DIR"; return 2
  unless Lean.versionString == version do
    IO.eprintln s!"expected Lean {version}, found {Lean.versionString}"
    return 2
  initSearchPath (← findSysroot)
  let searchPath ← searchPathRef.get
  let ref ← load refDir searchPath
  let main ← load mainDir searchPath
  let base ← importModules main.imports {}
  let mut fileProblem : Option String := none
  let mut env := main.env.toKernelEnv
  try
    env ← base.toKernelEnv.replay main.own
  catch e =>
    fileProblem := some s!"the kernel rejects the file: {e}"
  for (n, c) in ref.own do
    if c.isUnsafe || c.isPartial then continue
    match main.own[n]? with
    | some c' =>
      unless unchanged c c' do
        fileProblem := fileProblem <|> some s!"a proof changes the meaning of {n}"
    | none =>
      -- `sorry` can leave auxiliary lemmas behind that the real proof lacks.
      unless n.isInternalDetail do
        fileProblem := fileProblem <|> some s!"a proof hides the declaration {n}"
  let mut line ← (← IO.getStdin).getLine
  while line != "" do
    let str := (line.dropEndWhile (· == '\n')).toString
    let name : Name := .str (.mkSimple space) str
    match main.own[name]? with
    | some (.thmInfo _) => report str fileProblem (axiomsOf env name)
    | _ => report str (some "the theorem is missing from the compiled file") #[]
    line ← (← IO.getStdin).getLine
  return 0
