import SynchronousBinary.Shared.Projections.VectorStateSeparation

/-! Finite moments of a normalized contracting functional are limits of
convex combinations of actual unit-vector moments. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
open ContinuousLinearMap
open scoped InnerProductSpace
variable {I H : Type*} [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def vectorMomentSet (T : I → H →L[ℂ] H) : Set (I → ℝ) :=
  {m | ∃ x : H, ‖x‖ = 1 ∧ ∀ i, m i = (inner ℂ (T i x) x).re}

theorem functional_moments_mem_vector_closure
    (φ : (H →L[ℂ] H) →L[ℂ] ℂ) (hφ : ∀ X, ‖φ X‖ ≤ ‖X‖) (h1 : φ 1 = 1)
    (T : I → H →L[ℂ] H) (hT : ∀ i, (T i).IsSymmetric) :
    (fun i => (φ (T i)).re) ∈ closure (convexHull ℝ (vectorMomentSet T)) := by
  classical
  by_contra hn
  obtain ⟨f, r, hf, hr⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (vectorMomentSet T)).closure isClosed_closure hn
  let c : I → ℝ := fun i => f (Pi.single i 1)
  have hfcoord (m : I → ℝ) : f m = ∑ i, c i * m i := by
    have he : m = ∑ i, m i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply, Finset.sum_apply]
    conv_lhs => rw [he]
    simp [c, mul_comm]
  let S : H →L[ℂ] H := ∑ i, (c i : ℂ) • T i
  have hS : S.IsSymmetric := by
    intro x y
    simp only [S, ContinuousLinearMap.coe_coe, sum_apply, sum_inner, inner_sum,
      smul_apply, inner_smul_left, inner_smul_right]
    apply Finset.sum_congr rfl
    intro i _
    have hi : inner ℂ (T i x) y = inner ℂ x (T i y) := hT i x y
    rw [hi]
    simp
  have hs (x : H) : (inner ℂ (S x) x).re =
      f (fun i => (inner ℂ (T i x) x).re) := by
    rw [hfcoord]
    simp only [S, sum_apply, sum_inner, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_apply, inner_smul_left]
    simp
  have he : (φ S).re = f (fun i => (φ (T i)).re) := by
    rw [hfcoord]
    simp only [S, map_sum, map_smul, smul_eq_mul]
    simp
  have hb : ∀ x, ‖x‖ = 1 → (inner ℂ (S x) x).re ≤ r := by
    intro x hx
    rw [hs]
    apply le_of_lt
    apply hf
    apply subset_closure
    apply subset_convexHull
    exact ⟨x, hx, fun _ => rfl⟩
  have hle := functional_le_of_quadratic_bound φ hφ h1 S hS r
    (quadratic_bound_of_unit_bound S r hb)
  rw [he] at hle
  exact (not_lt_of_ge hle) hr

end SynchronousBinary.GrowthAnalysis
