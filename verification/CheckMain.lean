import SynchronousBinary.EightQuestionSeparation
import Lean.Util.CollectAxioms

-- Inspect the mathematical definitions and the complete endpoint statements.
#print SynchronousBinary.Table
#print SynchronousBinary.SynchronousTable
#print SynchronousBinary.MatrixApproximable
#print SynchronousBinary.QuantumCorrelations.FiniteTensorRealizable
#print SynchronousBinary.QuantumCorrelations.CommutingRealizable
#check SynchronousBinary.four_projection_complex_approximation
#check SynchronousBinary.QuantumCorrelations.four_eight_main

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``SynchronousBinary.four_projection_complex_approximation,
      ``SynchronousBinary.QuantumCorrelations.four_eight_main] do
    for ax in (← collectAxioms name) do
      unless allowed.contains ax do
        throwError "Unapproved axiom in {name}: {ax}"
    logInfo m!"PASS: {name}; only propext, Classical.choice, Quot.sound."
