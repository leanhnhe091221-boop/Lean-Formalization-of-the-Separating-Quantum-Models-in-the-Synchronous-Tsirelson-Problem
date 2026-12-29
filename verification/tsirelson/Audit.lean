import TsirelsonSolution
import TsirelsonCoreSolution
import Lean.Util.CollectAxioms

/-! Check the paper interfaces against the underlying proofs. Also inspect private helpers. -/
set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let readJson (s : String) := do
    let t ← IO.FS.readFile ("verification/tsirelson/" ++ s ++ ".json")
    IO.ofExcept (Json.parse t)
  let env ← getEnv
  let config ← readJson "comparator"
  let core ← readJson "core"
  let coreNames ← IO.ofExcept (core.getObjValAs? (Array String) "theorem_names")
  let catalog ← readJson "targets"
  let names ← IO.ofExcept (config.getObjValAs? (Array String) "theorem_names")
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut coreSeen : NameSet := {}
  for target in coreNames do
    let name := target.toName
    unless name.getPrefix == `TsirelsonCore do throwError "Unexpected name {name}"
    let some (.thmInfo _) := env.find? name | throwError "Missing core theorem {name}"
    if coreSeen.contains name then throwError "Repeated core theorem {name}"
    coreSeen := coreSeen.insert name
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "Unapproved axiom in {name} {ax}"
  let mut seen : NameSet := {}
  let mut wrappers : Nat := 0
  for target in names do
    let name := target.toName
    if seen.contains name then throwError "Duplicate target {name}"
    seen := seen.insert name
    let some (.thmInfo val) := env.find? name | throwError "Missing theorem {name}"
    if name.getPrefix == `TsirelsonVerification then
      let lib := (← IO.ofExcept (catalog.getObjValAs? String target)).toName
      let some (.thmInfo src) := env.find? lib | throwError "Missing proof {lib}"
      let ps := val.levelParams.map mkLevelParam
      let ty := src.type.instantiateLevelParams src.levelParams ps
      unless ← liftTermElabM (Meta.isDefEq val.type ty) do
        throwError "Different types for {name} and {lib}"
      wrappers := wrappers + 1
    else unless (`SynchronousBinary.Tsirelson).isPrefixOf name do
      throwError "Unexpected library target {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "Unapproved axiom in {name} {ax}"
  unless wrappers == (← IO.ofExcept catalog.getObj?).size do
    throwError "Catalog does not match the paper interfaces"
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if info.isTheorem && name.getPrefix == `TsirelsonVerification && !seen.contains name then
      throwError "Missing interface target {name}"
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if mod == `TsirelsonCoreSolution && info.isTheorem && !name.isInternal && !coreSeen.contains name then
      throwError "Missing core target {name}"
    unless mod.toString.startsWith "SynchronousBinary.Tsirelson." do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "Unapproved axiom in {name} {ax}"
    count := count + 1
    if info.isTheorem && !name.isInternal && (← findDeclarationRanges? name).isSome then
      unless seen.contains name do throwError "Missing library target {name}"
  logInfo m!"PASS {coreNames.size} core solutions, {names.size} extended targets, {wrappers} explicit interfaces, {count} declarations audited."
