/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Groups/LambdaChecks.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import SynchronousBinary.Reference.Certificates.ReferenceCertificatesLambdaNormalized

/-!
# Counts of the canonical presentation

The checked chunk and merge certificates identify the actual normalization
program with a candidate table. Only the final table counts are computed here.
-/



namespace SynchronousBinary.Lambda

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem normalized_relator_count : normalizedRelators.length = 12863 := by
  rw [Certificate.normalized_eq_table]
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem normalized_relator_total_length :
    (normalizedRelators.map List.length).sum = 118095 := by
  rw [Certificate.normalized_eq_table]
  decide +kernel

end SynchronousBinary.Lambda
