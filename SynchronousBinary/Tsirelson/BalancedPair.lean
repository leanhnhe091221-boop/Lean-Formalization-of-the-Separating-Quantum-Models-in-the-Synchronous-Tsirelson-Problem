import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination

/-! Planar coordinates for a rank-at-most-two real Gram configuration (§3.5). -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open scoped RealInnerProductSpace

/-- Keep the coordinate along the first unit vector and take the length of
the orthogonal component of the second as the scale in the other direction.
No division is necessary, so collinear spanning pairs are allowed. -/
theorem pair_planar {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : Fin 4 → H) (hu : ∀ i, ⟪v i, v i⟫ = 1) (p q : Fin 4)
    (h : ∀ i, v i ∈ Submodule.span ℝ {v p, v q}) :
    ∃ x y : Fin 4 → ℝ, ∀ i j, ⟪v i, v j⟫ = x i * x j + y i * y j := by
  choose a b hab using fun i => Submodule.mem_span_pair.mp (h i)
  let c := ⟪v p, v q⟫
  let d := ‖v q - c • v p‖
  have hd : d ^ 2 = 1 - c ^ 2 := by
    dsimp [d, c]
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (v p) (v q), hu]
    ring
  refine ⟨fun i => a i + b i * c, fun i => b i * d, ?_⟩
  intro i j
  rw [← hab i, ← hab j]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (v p) (v q), hu, c]
  unfold c at hd
  linear_combination -(b i * b j) * hd

end SynchronousBinary.Tsirelson
