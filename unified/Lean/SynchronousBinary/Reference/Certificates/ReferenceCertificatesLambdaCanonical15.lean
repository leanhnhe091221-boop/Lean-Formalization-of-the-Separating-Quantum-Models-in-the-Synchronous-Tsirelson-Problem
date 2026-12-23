/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Certificates/LambdaCanonical15.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import SynchronousBinary.Reference.Certificates.ReferenceCertificatesLambdaCanonical13

/-! Kernel-checked canonicalization of bounded chunks. Two dependency chains bound build concurrency. -/

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000


namespace SynchronousBinary.Lambda.Certificate

theorem clean_120_correct :
    (raw_120.map canonical).filter (fun r => !r.isEmpty) = clean_120 := by
  decide +kernel

theorem clean_121_correct :
    (raw_121.map canonical).filter (fun r => !r.isEmpty) = clean_121 := by
  decide +kernel


end SynchronousBinary.Lambda.Certificate
