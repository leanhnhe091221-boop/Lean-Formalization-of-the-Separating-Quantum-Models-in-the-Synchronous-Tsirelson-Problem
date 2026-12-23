import SynchronousBinary.Shared.Analysis.PositiveEffectsNormalization
import SynchronousBinary.Shared.Projections.POVMMomentBounds

/-! Exact normalization inside a matrix projection corner. Adding the
complement at one outcome reduces this to normalization at the identity. -/
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem normalize_corner_effects {I : Type*} [Fintype I] [Nonempty I] {d : ℕ}
    (E : CMatrix d) (hE : IsStarProjection E) (A : I → CMatrix d)
    (hA : ∀ i, 0≤A i) (hAE : ∀ i, A i≤E)
    (hEA : ∀ i, E*A i*E=A i) (r : ℕ) :
    ∃ C : I → CMatrix d, (∀ i, 0≤C i) ∧ (∑ i, C i=E) ∧
      (∀ i, E*C i*E=C i) ∧
      ∀ i, rectHSNorm r (C i-A i)≤2*rectHSNorm r ((∑ j, A j)-E) := by
  classical
  let i₀ : I := Classical.choice ‹Nonempty I›
  let B (i : I) := A i+if i=i₀ then 1-E else 0
  have hB (i : I) : 0≤B i := by
    dsimp only [B]
    split_ifs
    · exact add_nonneg (hA i) (sub_nonneg.mpr hE.le_one)
    · simpa using hA i
  have hB1 (i : I) : B i≤1 := by
    dsimp only [B]
    split_ifs
    · calc
        A i+(1-E) ≤ E+(1-E) := add_le_add (hAE i) le_rfl
        _ = 1 := by abel
    · simpa using (hAE i).trans hE.le_one
  have hBE (i : I) : E*B i*E=A i := by
    dsimp only [B]
    split_ifs <;>
      simp only [mul_add,mul_sub,mul_one,
        hE.isIdempotentElem.eq,hEA,sub_self,add_zero]
  have hsum : (∑ i, B i)-1=(∑ i, A i)-E := by
    simp only [B,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    abel
  obtain ⟨D,hD,hDs,hDe⟩ := normalize_positive_effects B hB hB1 r
  let C (i : I) := E*D i*E
  refine ⟨C,(fun i => hE.isSelfAdjoint.conjugate_nonneg (hD i)),?_,?_,?_⟩
  · simp only [C,← Matrix.mul_sum,← Matrix.sum_mul,hDs,mul_one,hE.isIdempotentElem.eq]
  · intro i
    dsimp only [C]
    simp only [← mul_assoc,hE.isIdempotentElem.eq]
    simp only [mul_assoc,hE.isIdempotentElem.eq]
  · intro i
    have he : C i-A i=E*(D i-B i)*E := by
      rw [mul_sub,sub_mul,hBE]
    rw [he]
    calc
      _ ≤ rectHSNorm r (D i-B i) :=
        (rectHSNorm_mul_positive_contraction_right r hE.nonneg hE.le_one _).trans
          (rectHSNorm_mul_positive_contraction_left r hE.nonneg hE.le_one _)
      _ ≤ 2*rectHSNorm r ((∑ j, A j)-E) := by simpa only [hsum] using hDe i

end SynchronousBinary.MatrixAnalysis
