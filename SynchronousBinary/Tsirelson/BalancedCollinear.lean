import SynchronousBinary.Tsirelson.BalancedElliptope
import Mathlib.Analysis.Convex.Extreme

/-! Rank one in §3.5. The balanced moments are the midpoint of two
complementary deterministic assignments in dimension one. -/
noncomputable section
namespace SynchronousBinary.Tsirelson

theorem deterministic_matrix_realization {ι : Type*} (x : ι → ℝ)
    (hx : ∀ i, x i * x i = x i) :
    ∃ P : ι → Matrix (Fin 1) (Fin 1) ℂ, (∀ i, IsMatrixProjection (P i)) ∧
      (fun i j => x i * x j) = matrixMoments P := by
  refine ⟨fun i => Matrix.of fun _ _ => (x i : ℂ), ?_, ?_⟩
  · intro i
    constructor
    · apply Matrix.ext
      intro j k
      simp [Matrix.mul_apply, ← Complex.ofReal_mul, hx]
    · apply Matrix.ext
      intro j k
      simp [Matrix.conjTranspose_apply]
  · funext i j
    simp [matrixMoments, Matrix.trace, Matrix.diag, Matrix.mul_apply]

theorem balanced_signs_not_extreme {m : Moments (Fin 4)} (h : ∀ i, m i i = 1/2)
    (z : Fin 4 → ℝ) (hz : ∀ i, z i ^ 2 = 1)
    (he : ∀ i j, 4 * m i j - 1 = z i * z j) :
    m ∉ (D 4).extremePoints ℝ := by
  let x (i : Fin 4) := (1 + z i)/2
  let y (i : Fin 4) := (1 - z i)/2
  have hx (i : Fin 4) : x i * x i = x i := by
    unfold x
    linarith only [hz i]
  have hy (i : Fin 4) : y i * y i = y i := by
    unfold y
    linarith only [hz i]
  have hmx : (fun i j => x i * x j) ∈ D 4 :=
    matrix_mem_D ⟨1, by decide, deterministic_matrix_realization x hx⟩
  have hmy : (fun i j => y i * y j) ∈ D 4 :=
    matrix_mem_D ⟨1, by decide, deterministic_matrix_realization y hy⟩
  intro hm
  have hEq : (fun i j => x i * x j) = m := by
    apply hm.2 hmx hmy
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext i j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, y]
    linarith only [he i j]
  exact half_not_size_one h (hEq ▸ deterministic_matrix_realization x hx)

end SynchronousBinary.Tsirelson
