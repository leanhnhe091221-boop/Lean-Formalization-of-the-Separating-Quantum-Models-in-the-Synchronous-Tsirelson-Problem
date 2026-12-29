import SynchronousBinary.Tsirelson.AppendixADifferential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Restriction of the differential of the power traces to a finite
window. At an upper triangular cut with one separating site, the lower
left block of the first variation has only one potentially nonzero column.
The characteristic polynomial of the tail eliminates its contribution
to the power traces, up to a multiple of the separating site's variation. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix Polynomial
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem solve_aeval {A : Matrix ι ι ℝ} {p : ℝ[X]} (h : IsUnit (aeval A p)) (k : ℕ) :
    ∃ q : ℝ[X], aeval A (p*q) = A ^ k := by
  let W := (aeval A : ℝ[X] →ₐ[ℝ] Matrix ι ι ℝ).range
  let w : W := ⟨aeval A p, p, rfl⟩
  let f : W →ₗ[ℝ] W := LinearMap.mul ℝ W w
  have hi : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    exact h.mul_right_inj.mp (congrArg Subtype.val e)
  have hAk : A ^ k ∈ W := ⟨X ^ k, aeval_X_pow A⟩
  obtain ⟨u,hu⟩ := LinearMap.injective_iff_surjective.mp hi ⟨_,hAk⟩
  obtain ⟨q,hq⟩ := u.property
  refine ⟨q,?_⟩
  change aeval A q = u.val at hq
  rw [map_mul,hq]
  exact congrArg Subtype.val hu

theorem aeval_blocks (A : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (T : Matrix κ κ ℝ) (p : ℝ[X]) :
    ∃ V : Matrix ι κ ℝ, aeval (fromBlocks A U 0 T) p =
      fromBlocks (aeval A p) V 0 (aeval T p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨0,?_⟩
    ext (i|i) (j|j) <;> simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
  | add p q hp hq =>
    obtain ⟨V,hV⟩ := hp
    obtain ⟨W,hW⟩ := hq
    exact ⟨V+W, by simp [hV,hW,fromBlocks_add]⟩
  | monomial n a ih =>
    obtain ⟨V,hV⟩ := ih
    rw [pow_succ, ← mul_assoc]
    refine ⟨aeval A (C a * X ^ n) * U + V * T, ?_⟩
    rw [map_mul, hV, aeval_X, fromBlocks_multiply]
    simp

theorem trace_aeval_zero {K B : Matrix ι ι ℝ}
    (h : ∀ k : ℕ, trace (K ^ k * B) = 0) (p : ℝ[X]) :
    trace (aeval K p * B) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,add_mul,trace_add,hp,hq,add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, aeval_X_pow, mul_assoc,
      ← Algebra.smul_def, trace_smul, h, smul_zero]

omit [DecidableEq ι] [DecidableEq κ] in
theorem trace_restrict {r : ι} {V : Matrix ι κ ℝ} {B : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hV : ∀ j, V r j = 0) (hB : ∀ i j, j ≠ r → B (.inr i) (.inl j) = 0)
    (A : Matrix ι ι ℝ) :
    trace (fromBlocks A V 0 0 * B) = trace (A * B.toBlocks₁₁) := by
  have hz (i j) : V i j * B (.inr j) (.inl i) = 0 := by
    by_cases hi : i = r
    · simp [hi,hV]
    · simp [hB j i hi]
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type, hz, Matrix.toBlocks₁₁]

omit [DecidableEq ι] in
theorem mul_row {A : Matrix ι ι ℝ} {r : ι} (h : ∀ j, j ≠ r → A r j = 0)
    {κ : Type} (B : Matrix ι κ ℝ) (j : κ) :
    (A * B) r j = A r r * B r j := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · intro i _ hi
    simp [h i hi]
  · simp

theorem pow_row_diag {A : Matrix ι ι ℝ} {r : ι} (h : ∀ j, j ≠ r → A r j = 0) (k : ℕ) :
    (A ^ k) r r = (A r r)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_row h,ih,pow_succ']

theorem trace_block_derivative {r : ι} {A : Matrix ι ι ℝ} {U : Matrix ι κ ℝ}
    {T : Matrix κ κ ℝ} {B : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hA : ∀ j, j ≠ r → A r j = 0)
    (hB : ∀ i j, j ≠ r → B (.inr i) (.inl j) = 0)
    (hT : IsUnit (aeval A T.charpoly))
    (h : ∀ k : ℕ, trace ((fromBlocks A U 0 T) ^ k * B) = 0) (k : ℕ) :
    trace (A ^ k * B.toBlocks₁₁) = (A r r) ^ k * trace B.toBlocks₁₁ := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨q,hq⟩ := solve_aeval hT k
    obtain ⟨V,hV⟩ := aeval_blocks A U T (T.charpoly*q)
    have ht : aeval T (T.charpoly*q) = 0 := by
      rw [map_mul, T.aeval_self_charpoly, zero_mul]
    rw [hq,ht] at hV
    have e₀ := trace_aeval_zero h (T.charpoly*q)
    rw [hV] at e₀
    have e₁ := trace_aeval_zero h (X*(T.charpoly*q))
    rw [map_mul, aeval_X, hV, fromBlocks_multiply] at e₁
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero] at e₁
    have e : trace (fromBlocks (A * A^k - A r r • A^k)
        (A * V - A r r • V) 0 0 * B) = 0 := by
      have he : fromBlocks (A * A^k - A r r • A^k)
          (A * V - A r r • V) (0 : Matrix κ ι ℝ) 0 =
          fromBlocks (A * A^k) (A * V) 0 0 - A r r • fromBlocks (A^k) V 0 0 := by
        ext (i|i) (j|j) <;> simp
      rw [he,sub_mul,trace_sub,e₁,smul_mul_assoc,trace_smul,e₀,smul_zero,sub_zero]
    have hz (j : κ) : (A * V - A r r • V) r j = 0 := by
      rw [Matrix.sub_apply, mul_row hA, Matrix.smul_apply, smul_eq_mul,sub_self]
    rw [trace_restrict hz hB, sub_mul, trace_sub, smul_mul_assoc, trace_smul, ih,
      smul_eq_mul, ← mul_assoc, ← pow_succ', ← pow_succ', sub_eq_zero] at e
    exact e

end SynchronousBinary.Tsirelson.AppendixA
