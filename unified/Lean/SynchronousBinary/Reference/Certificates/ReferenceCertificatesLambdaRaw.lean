/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Certificates/LambdaRaw.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import SynchronousBinary.Reference.Certificates.ReferenceCertificatesLambdaRawData

/-! Exact equality of the candidate table with the typed relation generator. -/


namespace SynchronousBinary.Lambda.Certificate

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem raw_eq_table : rawRelators = rawTable := by decide +kernel

end SynchronousBinary.Lambda.Certificate
