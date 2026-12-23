/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Certificates/LambdaNormalized.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import SynchronousBinary.Reference.Certificates.ReferenceCertificatesLambdaCanonical
import SynchronousBinary.Reference.Certificates.ReferenceCertificatesLambdaSort00

/-! The normalization program equals the fully checked candidate table. -/

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000


namespace SynchronousBinary.Lambda.Certificate

theorem clean_table_eq_sort_input : cleanTable = input_000 := by decide +kernel

theorem output_eraseReps : output_000.eraseReps = normalizedTable := by decide +kernel

theorem normalized_eq_table : normalizedRelators = normalizedTable := by
  rw [normalizedRelators, clean_eq_table, clean_table_eq_sort_input]
  change (KernelSort.sort wordLE input_000).eraseReps = normalizedTable
  rw [KernelSort.sort, input_000_length, sort_000_correct, output_eraseReps]

end SynchronousBinary.Lambda.Certificate
