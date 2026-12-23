import SynchronousBinary.Four.Growth.GrowthTraceMixtures
import SynchronousBinary.Shared.Correlations.FiniteSpatialApproximation

/-! The specified trace has finite-dimensional spatial projection models to arbitrary accuracy. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
variable {N : ℕ}
open FourWordSpan Filter Topology
open scoped ComplexOrder TensorProduct
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem exists_finite_spatial_trace_mixture
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1)
    (htr : ∀ a b, τ (a*b) = τ (b*a))
    (hfaith : ∀ a, τ (star a*a) = 0 → a = 0)
    (P : Fin N → A) (hP : ∀ i, IsStarProjection (P i))
    (hg : Tendsto (fun n : ℕ => (Module.finrank ℂ (wordSpace (K := ℂ) P n) : ℝ)^
      ((1 : ℝ)/n)) atTop (𝓝 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (V W : Submodule ℂ τ.GNS), FiniteDimensional ℂ V ∧ FiniteDimensional ℂ W ∧
      ∃ (J : Type) (_ : Fintype J) (w : J → ℝ)
        (Q : Fin N → V →L[ℂ] V) (R : Fin N → W →L[ℂ] W) (η : J → V ⊗[ℂ] W),
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, ‖η j‖ = 1) ∧
        (∀ i, (Q i).IsSymmetricProjection) ∧ (∀ i, (R i).IsSymmetricProjection) ∧
        ∀ (i j : Option (Fin N)),
          |(∑ k, w k * (inner ℂ
            (TensorProduct.mapL (Option.elim' 1 Q i) (Option.elim' 1 R j) (η k)) (η k)).re) -
              (τ (Option.elim' 1 P i * Option.elim' 1 P j)).re| < ε := by
  classical
  obtain ⟨ρ, _, _, hρ⟩ := exists_spatial_trace_mixtures τ hτ htr hfaith P
    (fun i => (hP i).isSelfAdjoint) hg
  obtain ⟨J, hJ, w, ξ, hw, hw1, hξ, hx⟩ := hρ (ε/2) (by positivity)
  let Q₀ := fun i => τ.gnsStarAlgHom (P i)
  let R₀ := fun i => ρ (MulOpposite.op (P i))
  have hQ₀ i : IsStarProjection (Q₀ i) := (hP i).map τ.gnsStarAlgHom
  have hR₀ i : IsStarProjection (R₀ i) := by
    apply IsStarProjection.map _ ρ
    exact ⟨congrArg MulOpposite.op (hP i).isIdempotentElem.eq,
      congrArg MulOpposite.op (hP i).isSelfAdjoint.star_eq⟩
  obtain ⟨V, W, hV, hW, Q, R, η, hQ, hR, hη, he⟩ :=
    exists_finite_spatial_projection_approximation Q₀ hQ₀ R₀ hR₀ ξ hξ (ε/2) (by positivity)
  refine ⟨V, W, hV, hW, J, hJ, w, Q, R, η, hw, hw1, hη, hQ, hR, ?_⟩
  intro i j
  let a : J → ℝ := fun k => (inner ℂ
    (TensorProduct.mapL (Option.elim' 1 Q i) (Option.elim' 1 R j) (η k)) (η k)).re
  let b : J → ℝ := fun k => (inner ℂ
    (completedSpatial (Option.elim' 1 Q₀ i) (Option.elim' 1 R₀ j) (ξ k)) (ξ k)).re
  have hb : |(∑ k, w k*b k) - (τ (Option.elim' 1 P i * Option.elim' 1 P j)).re| < ε/2 := by
    have h := hx (i,j)
    have hl : τ.gnsStarAlgHom (Option.elim' 1 P i) = Option.elim' 1 Q₀ i := by cases i <;> simp [Q₀]
    have hr : ρ (MulOpposite.op (Option.elim' 1 P j)) = Option.elim' 1 R₀ j := by cases j <;> simp [R₀]
    simpa only [hl, hr, b, completedSpatial_eq_completion] using h
  have hab : |(∑ k, w k*a k) - ∑ k, w k*b k| ≤ ε/2 := by
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ k, (w k*a k - w k*b k)| ≤ ∑ k, |w k*a k - w k*b k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, w k * |a k-b k| := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw k)]
      _ ≤ ∑ k, w k*(ε/2) := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (he i j k).le (hw k)
      _ = ε/2 := by rw [← Finset.sum_mul, hw1, one_mul]
  have ht := abs_sub_le (∑ k, w k*a k) (∑ k, w k*b k)
    (τ (Option.elim' 1 P i * Option.elim' 1 P j)).re
  change |(∑ k, w k*a k) - (τ (Option.elim' 1 P i * Option.elim' 1 P j)).re| < ε
  linarith

end SynchronousBinary.GrowthAnalysis
