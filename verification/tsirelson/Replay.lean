import Lean
import Lean.Replay
import Comparator

/-! Local verification using the vendored Comparator library on compiled modules.
Read the challenge and solution separately. Recheck the entire manuscript
proof layer in one kernel replay, as in LeanChecker.replayFromImports. This
is distinct from the standalone lean4export check from the empty environment. -/
open Lean

def isNewModule (n : Name) : Bool :=
  (`SynchronousBinary.Tsirelson).isPrefixOf n ||
    #[`TsirelsonCore, `TsirelsonSolution, `TsirelsonCoreSolution,
      `TsirelsonCoreChallenge, `TsirelsonChallenge].contains n

abbrev Constants := Std.HashMap Name ConstantInfo

structure Scope where
  ext : NameSet := {}
  seen : NameSet := {}
  decls : Constants := {}

def readScope (roots : Array Name) : IO Scope := do
  let mut todo := roots
  let mut ctx : Scope := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if ctx.seen.contains name then continue
    if !isNewModule name then
      ctx := {ctx with ext := ctx.ext.insert name}
      continue
    let (data, _) ← readModuleData (← findOLean name)
    if data.isModule then throw (IO.userError s!"Expected ordinary import module {name}")
    let mut decls := ctx.decls
    for c in data.constants do
      if let some v := decls[c.name]? then
        unless v == c do throw (IO.userError s!"Conflicting declarations {c.name}")
      decls := decls.insert c.name c
    ctx := {ctx with seen := ctx.seen.insert name, decls}
    todo := todo ++ data.imports.map (·.module)
  return ctx

def mergeScope (base fresh : Constants) : IO Constants := do
  let mut out := base
  for (n,v) in fresh do
    if let some old := out[n]? then
      unless old == v do throw (IO.userError s!"Unexpected override {n}")
    out := out.insert n v
  return out

def compareFiles (file : String) (challenge solution : Export.ExportedEnv) : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile ("verification/tsirelson/"++file++".json")))
  let names := (← IO.ofExcept (json.getObjValAs? (Array String) "theorem_names")).map String.toName
  let legal := #[``propext, ``Quot.sound, ``Classical.choice]
  let prim := #[``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div,
    ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft,
    ``Nat.shiftRight, ``String.ofList, ``Char.ofNat, ``List, ``eagerReduce]
  IO.ofExcept (Comparator.compareAt challenge solution (names ++ legal) #[] prim)
  IO.ofExcept (Comparator.checkAxioms solution names #[] legal)
  IO.println s!"PASS {file} Comparator.compareAt and Comparator.checkAxioms for {names.size} targets"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let core := args == ["--core"]
  let roots := if core then #[`TsirelsonCoreSolution] else #[`TsirelsonCoreSolution,`TsirelsonSolution]
  let sol ← readScope roots
  IO.println s!"Read {sol.seen.toList.length} local solution modules"
  (← IO.getStdout).flush
  let coreRef ← readScope #[`TsirelsonCoreChallenge]
  unless coreRef.seen.toList.all (fun n => #[`TsirelsonCoreChallenge, `TsirelsonCore,
      `SynchronousBinary.Tsirelson.Definitions, `SynchronousBinary.Tsirelson.BinaryModels,
      `SynchronousBinary.Tsirelson.RestrictedDefinitions,
      `SynchronousBinary.Tsirelson.FiveDefinitions].contains n) do
    throw (IO.userError "Core challenge unexpectedly imports solutions")
  let extRef ← if core then pure ({} : Scope) else readScope #[`TsirelsonChallenge]
  for name in [`TsirelsonCoreChallenge,`TsirelsonChallenge] do
    if sol.seen.contains name then throw (IO.userError "Reference in solution imports")
  let old := sol.ext.toList ++ coreRef.ext.toList ++ extRef.ext.toList
  let base ← importModules (old.eraseDups.toArray.map fun n => {module := n}) {}
  for n in base.header.moduleNames do
    if isNewModule n then throw (IO.userError s!"Proof contaminates base {n}")
  let env := base.constants.map₁
  let solution : Export.ExportedEnv := ⟨← mergeScope env sol.decls,#[]⟩
  compareFiles "core" ⟨← mergeScope env coreRef.decls,#[]⟩ solution
  compareFiles "v3" ⟨← mergeScope env coreRef.decls,#[]⟩ solution
  unless core do
    compareFiles "comparator" ⟨← mergeScope env extRef.decls,#[]⟩ solution
  IO.println s!"Replaying {sol.decls.size} declarations over the existing project and mathlib"
  (← IO.getStdout).flush
  let checked ← base.replay sol.decls
  for (name,info) in sol.decls do
    if info.isTheorem && (checked.toKernelEnv.find? name).isNone then
      throw (IO.userError s!"Missing theorem after replay {name}")
  IO.println s!"PASS Lean kernel replay of {sol.seen.toList.length} local modules"
