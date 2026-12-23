import SynchronousBinary.Four.Exact.Maximizer
import Mathlib.Analysis.Matrix.Order

/-!
# The real Gram matrix of four symmetries

We first prove positivity for a normalized matrix trace and pass the
quadratic inequalities to the closure. Thus the half-marginal construction
does not need extremality or an extra choice of tracial model.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

abbrev Vec := Fin 4 → ℝ

def symmetryGram (m : Moment) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => 4 * m i j - 2 * m i i - 2 * m j j + 1

lemma symmetryGram_apply (m : Moment) (i j : Fin 4) :
    symmetryGram m i j = 4 * m i j - 2 * m i i - 2 * m j j + 1 := rfl

private lemma gram_matrix_entry {d : ℕ} (hd : 0 < d) (P : Fin 4 → Mat d)
    (hp : ∀ i, IsStarProjection (P i)) (i j : Fin 4) :
    normalizedRealTrace d (star (P i + P i - 1) * (P j + P j - 1)) =
      symmetryGram (matrixMoments P) i j := by
  let τ := normalizedRealTrace d
  have ht : τ 1 = 1 := (normalizedMatrixTrace d hd).normalized
  have hdiag (k) : matrixMoments P k k = τ (P k) := by
    rw [matrixMoments, (hp k).isIdempotentElem.eq]
    rfl
  rw [symmetryGram_apply, hdiag, hdiag]
  change τ _ = 4 * τ (P i * P j) - _ - _ + 1
  simp only [star_sub, star_add, star_one, (hp i).isSelfAdjoint.star_eq, sub_mul,
    mul_sub, add_mul, mul_add, one_mul, mul_one, map_add, map_sub, ht]
  ring

lemma gram_matrix_nonneg {m : Moment} (hm : MatrixRealizable m) (x : Vec) :
    0 ≤ star x ⬝ᵥ symmetryGram m *ᵥ x := by
  obtain ⟨d,hd,P,hp,rfl⟩ := (matrix_iff_realizedAt m).mp hm
  let S (i : Fin 4) := P i + P i - 1
  let T := ∑ i, x i • S i
  have h : 0 ≤ normalizedRealTrace d (star T * T) := (normalizedMatrixTrace d hd).positive T
  have he (i j) : normalizedRealTrace d (star (S i) * S j) =
      symmetryGram (matrixMoments P) i j := gram_matrix_entry hd P hp i j
  have hsum : normalizedRealTrace d (star T * T) =
      star x ⬝ᵥ symmetryGram (matrixMoments P) *ᵥ x := by
    unfold T
    rw [star_sum, Finset.sum_mul, map_sum]
    simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum, map_sum,
      star_smul, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, he]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rwa [← hsum]

theorem symmetryGram_psd {m : Moment} (hm : MatrixApproximable m) :
    (symmetryGram m).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.ext
    intro i j
    simp only [Matrix.conjTranspose_apply, star_trivial, symmetryGram_apply,
      (matrixApproximable_admissible m hm).1 j i]
    ring
  intro x
  have hc : Continuous (fun t : Moment => star x ⬝ᵥ symmetryGram t *ᵥ x) := by
    simp only [dotProduct, mulVec, symmetryGram_apply]
    fun_prop
  have hs := isClosed_le (continuous_const (y := 0)) hc
  exact (closure_minimal (s := {t : Moment | MatrixRealizable t})
    (fun _ ht => gram_matrix_nonneg ht x) hs) ((matrixApproximable_iff_mem_closure m).mp hm)

theorem half_gram_vectors {m : Moment} (hm : MatrixApproximable m)
    (hh : ∀ i, m i i = 1 / 2) :
    ∃ v : Fin 4 → Vec, (∀ i, ∑ k, (v i k)^2 = 1) ∧
      ∀ i j, ∑ k, v i k * v j k = 4 * m i j - 1 := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (symmetryGram_psd hm).nonneg
  let v : Fin 4 → Vec := fun i k => B k i
  have he (i j) : ∑ k, v i k * v j k = 4 * m i j - 1 := by
    have ht := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j) hB
    simp only [symmetryGram_apply, hh, star_eq_conjTranspose, Matrix.mul_apply,
      Matrix.conjTranspose_apply, star_trivial] at ht
    unfold v
    linarith
  refine ⟨v, ?_,he⟩
  intro i
  simp only [sq, he, hh]
  norm_num

end SynchronousBinary.FourExact
