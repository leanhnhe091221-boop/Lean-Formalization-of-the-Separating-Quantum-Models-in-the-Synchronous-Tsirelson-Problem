import SynchronousBinary.Tsirelson
import Lean

/-! Emit the elaborated public types for inspection and interface generation. -/
open SynchronousBinary SynchronousBinary.Tsirelson
open SynchronousBinary.QuantumCorrelations SynchronousBinary.MatrixAnalysis
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder CStarAlgebra Classical Topology
open Lean Elab Command Meta
set_option pp.maxSteps 500000
set_option maxHeartbeats 0
set_option maxRecDepth 10000
run_cmd do
  let env ← getEnv
  let mut out := #[]
  for (name, info) in env.constants.toList do
    unless info.isTheorem && !name.isInternal do continue
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless mod.toString.startsWith "SynchronousBinary.Tsirelson." do continue
    let type ← liftTermElabM do return (← Meta.ppExpr info.type).pretty 104
    let some rng ← findDeclarationRanges? name | continue
    out := out.push (Json.mkObj [("name", toJson name.toString), ("type", toJson type),
      ("module", toJson mod.toString), ("line", toJson rng.selectionRange.pos.line),
      ("params", toJson (info.levelParams.map Name.toString))])
  let path := (← IO.getEnv "TYPE_INDEX").getD "verification/tsirelson/types.json"
  IO.FS.writeFile path (Json.arr out).pretty
  logInfo m!"{out.size} public theorems"
