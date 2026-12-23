import SynchronousBinary.Shared.Analysis.SigmaMatrixObstruction
import SynchronousBinary.Matrix.Projections.MatrixUnitaryLifting

/-! The numbered solution group's central involution is killed in every
actual matrix tracial quotient over the natural-number hyperfilter. -/
namespace SynchronousBinary.Construction
open MatrixAnalysis Filter

theorem sigma_matrix_J_eq_one (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (φ : SigmaGroup →* unitary (MatrixTracialQuotient dims (hyperfilter ℕ : Filter ℕ))) :
    φ J_sigma = 1 := by
  let e := unitaryQuotientEquiv dims hd (hyperfilter ℕ)
  apply e.symm.injective
  have h := sigmaApproximatelyTrivial_iff_quotient_killed.mp
    sigma_approximately_trivial dims hd (e.symm.toMonoidHom.comp φ)
  exact h.trans (map_one e.symm).symm

end SynchronousBinary.Construction
