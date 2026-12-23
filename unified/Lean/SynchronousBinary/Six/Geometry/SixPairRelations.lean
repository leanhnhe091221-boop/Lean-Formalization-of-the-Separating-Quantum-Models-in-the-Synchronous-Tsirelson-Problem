import SynchronousBinary.Six.Geometry.SixFiveSourceRows
import SynchronousBinary.Shared.Projections.ProjectionPairCompletion
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-! Spectral bounds and the corrected companion for arbitrary realizations of a
biased projection pair. Multiplying the correction by the invertible H identifies
its kernel with the two character faces of the original pair. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open scoped ComplexOrder CStarAlgebra Ring
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma scalar_strict {c : ℝ} (hc : 0<c) : IsStrictlyPositive (c • (1:A)) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact ((isUnit_iff_ne_zero.mpr hc.ne').map (algebraMap ℝ A)).isStrictlyPositive
    (by rw [Algebra.algebraMap_eq_smul_one]; exact smul_nonneg hc.le zero_le_one)

omit [PartialOrder A] [StarOrderedRing A] in
lemma biased_selfAdjoint (p q : A) (hp : IsStarProjection p) (hq : IsStarProjection q) (δ : ℝ) : IsSelfAdjoint (biased p q δ) :=
  (hp.isSelfAdjoint.sub hq.isSelfAdjoint).add ((IsSelfAdjoint.all _).smul ((hp.isSelfAdjoint.add hq.isSelfAdjoint).sub (IsSelfAdjoint.one _)))

/-- Spectral gap `δ ≤ |H| ≤ 1`, both Clifford identities, and an exact
factorization of the off-diagonal correction. Inverses are genuine units. -/
theorem pair_relations (p q : A) (hp : IsStarProjection p) (hq : IsStarProjection q) (δ : ℝ) (hδ : 0<δ) (h1 : δ<1) :
    let D := p-q; let K := p+q-1; let H := biased p q δ; let C := companion p q δ
    IsUnit H ∧ IsSelfAdjoint C ∧ δ • (1:A) ≤ CFC.abs H ∧ CFC.abs H ≤ 1 ∧
    H^2+C^2 = (1+δ^2) • (1:A) ∧ H*C+C*H=(2*δ) • (1:A) ∧
    H*(C-δ • H⁻¹ʳ) = (1-δ^2) • (D*K) ∧ (C-δ • H⁻¹ʳ)*H = (1-δ^2) • (K*D) := by
  let D := p-q; let K := p+q-1; let H := biased p q δ; let C := companion p q δ
  have sd : IsSelfAdjoint D := hp.isSelfAdjoint.sub hq.isSelfAdjoint
  have sk : IsSelfAdjoint K := (hp.isSelfAdjoint.add hq.isSelfAdjoint).sub (IsSelfAdjoint.one _)
  have sh := biased_selfAdjoint p q hp hq δ
  have sc : IsSelfAdjoint C := sk.add ((IsSelfAdjoint.all δ).smul sd)
  have KD : K*D = -(D*K) := by simpa only [neg_mul] using difference_anticommute p q hp.isIdempotentElem.eq hq.isIdempotentElem.eq
  have KK : K*K=1-D*D := difference_square p q hp.isIdempotentElem.eq hq.isIdempotentElem.eq
  have hh : H^2 = D*D+δ^2 • (K*K) := by
    change (D+δ • K)^2=_
    simp only [sq,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,KD]; module
  have cc : C^2=K*K+δ^2 • (D*D) := by
    change (K+δ • D)^2=_
    simp only [sq,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,KD]; module
  have hc : H*C=δ • 1+(1-δ^2) • (D*K) := by
    change (D+δ • K)*(K+δ • D)=_
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,KD,KK]; module
  have ch : C*H=δ • 1+(1-δ^2) • (K*D) := by
    change (K+δ • D)*(D+δ • K)=_
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,KD,KK]; module
  have pos : 0 ≤ 1-δ^2 := by nlinarith [mul_pos (sub_pos.mpr h1) (by linarith : 0<1+δ)]
  have lo : δ^2 • (1:A) ≤ H^2 := by
    apply sub_nonneg.mp
    rw [hh,KK,show D*D+δ^2 • (1-D*D)-δ^2 • (1:A) = (1-δ^2) • (D*D) by module]
    exact smul_nonneg pos sd.mul_self_nonneg
  have hi : H^2 ≤ (1:A) := by
    apply sub_nonneg.mp; rw [hh, show (1:A)-(D*D+δ^2 • (K*K)) = (1-δ^2) • (K*K) by rw [KK]; module]
    exact smul_nonneg pos sk.mul_self_nonneg
  have unit := (isUnit_pow_iff (by decide : 2≠0)).mp (CStarAlgebra.isUnit_of_le _ lo (scalar_strict (sq_pos_of_pos hδ)))
  have absH : CFC.sqrt (H^2) = CFC.abs H := by change _=CFC.sqrt (star H*H); rw [sh.star_eq,sq]
  have dsq : (δ • (1:A))*(δ • 1) = δ^2 • 1 := by simp [smul_smul,sq]
  have sqrtlo := CFC.sqrt_le_sqrt _ _ lo
  rw [←dsq,CFC.sqrt_mul_self _ (smul_nonneg hδ.le zero_le_one),absH] at sqrtlo
  have sqrthi := CFC.sqrt_le_sqrt _ _ hi
  rw [absH,CFC.sqrt_one] at sqrthi
  refine ⟨unit,sc,sqrtlo,sqrthi,?_,?_,?_,?_⟩
  · change H^2+C^2 = _; rw [hh,cc,KK]; module
  · change H*C+C*H = _; rw [hc,ch,KD]; module
  · change H*(C-δ • H⁻¹ʳ) = _; rw [mul_sub,mul_smul_comm,Ring.mul_inverse_cancel _ unit,hc]; abel
  · change (C-δ • H⁻¹ʳ)*H = _; rw [sub_mul,smul_mul_assoc,Ring.inverse_mul_cancel _ unit,ch]; abel

end SynchronousBinary.Six.Front
