import SynchronousBinary.Matrix.Analysis.MatrixEffectNormalizer

/-! Lemma normalize-effects: exact normalization of positive matrix contractions. -/
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem normalize_positive_effects {I : Type*} [Fintype I] [Nonempty I] {d : ℕ}
    (A : I → CMatrix d) (hA : ∀ i, 0 ≤ A i) (hA1 : ∀ i, A i ≤ 1) (r : ℕ) :
    ∃ C : I → CMatrix d, (∀ i, 0 ≤ C i) ∧ (∑ i, C i=1) ∧
      ∀ i, rectHSNorm r (C i-A i) ≤ 2*rectHSNorm r ((∑ j, A j)-1) := by
  classical
  let S := ∑ i, A i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hA i
  let B := matrixEffectNormalizer S
  let R := 1-matrixClippedSum S
  have hB := matrixEffectNormalizer_bounds S
  have hR : 0 ≤ R := sub_nonneg.mpr (matrixClippedSum_bounds hS).2
  have hBS : B*S*B=matrixClippedSum S := matrixEffectNormalizer_sandwich hS
  let i₀ : I := Classical.choice ‹Nonempty I›
  let C (i : I) := B*A i*B+if i=i₀ then R else 0
  have hsum : (∑ i, B*A i*B)=B*S*B := by simp only [S,Matrix.mul_sum,Matrix.sum_mul]
  have herr (i : I) : rectHSNorm r (B*A i*B-A i) ≤ rectHSNorm r (S-1) :=
    (rectHSNorm_sandwich_error r (hA i) (hA1 i) hB.1 hB.2).trans (matrixEffectNormalizer_error r hS)
  have hRerr : rectHSNorm r R ≤ rectHSNorm r (S-1) := matrixClippedSum_residual_error r hS
  refine ⟨C,?_,?_,?_⟩
  · intro i
    apply add_nonneg (hB.1.isSelfAdjoint.conjugate_nonneg (hA i))
    split_ifs <;> first | exact hR | exact le_rfl
  · change (∑ i, (B*A i*B+if i=i₀ then R else 0))=1
    rw [Finset.sum_add_distrib,hsum,hBS]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    dsimp [R]
    abel
  · intro i
    change rectHSNorm r (B*A i*B+(if i=i₀ then R else 0)-A i) ≤ 2*rectHSNorm r (S-1)
    by_cases hi : i=i₀
    · rw [if_pos hi]
      have he : B*A i*B+R-A i=(B*A i*B-A i)+R := by abel
      rw [he]
      have h := rectHSNorm_add_le r (B*A i*B-A i) R
      linarith [herr i]
    · rw [if_neg hi,add_zero]
      have h := herr i
      nlinarith [rectHSNorm_nonneg r (S-1)]

end SynchronousBinary.MatrixAnalysis
