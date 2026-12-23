/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Certificates/LambdaSort00.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import SynchronousBinary.Reference.Certificates.ReferenceCertificatesLambdaSort01

/-! Each merge reuses the already proved child computations. -/

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000


namespace SynchronousBinary.Lambda.Certificate

theorem input_000_length : input_000.length = 15437 := by
  simp only [input_000, List.length_append, input_001_length, input_256_length]

theorem sort_000_correct :
    KernelSort.sortFuel wordLE 15437 input_000 = output_000 := by
  exact KernelSort.sortFuel_step wordLE 15436 7718 7719
    input_001 input_256 output_001 output_256 output_000
    input_001_length input_256_length (by decide) (by decide)
    sort_001_correct sort_256_correct (by decide +kernel)


end SynchronousBinary.Lambda.Certificate
