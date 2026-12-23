import SynchronousBinary.Four.Growth.GrowthTraceExtension
import SynchronousBinary.Shared.Projections.VectorStateClosure

/-! The given trace moments belong to the closed convex hull of spatial vector moments. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
variable {N : ℕ}
open FourWordSpan Filter Topology TracialGNS
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem trace_moments_mem_spatial_vector_closure
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1)
    (htr : ∀ a b, τ (a*b) = τ (b*a))
    (hfaith : ∀ a, τ (star a*a) = 0 → a = 0)
    (P : Fin N → A) (hP : ∀ i, IsSelfAdjoint (P i))
    (hg : Tendsto (fun n : ℕ => (Module.finrank ℂ (wordSpace (K := ℂ) P n) : ℝ)^
      ((1 : ℝ)/n)) atTop (𝓝 1)) :
    (fun ij : Fin N × Fin N => (τ (P ij.1 * P ij.2)).re) ∈
      closure (convexHull ℝ (vectorMomentSet (fun ij : Fin N × Fin N =>
        completedSpatial (τ.gnsStarAlgHom (P ij.1))
          (rightRepresentation τ htr (MulOpposite.op (P ij.2)))))) := by
  have hp (ij : Fin N × Fin N) : P ij.1 ∈ wordSpace (K := ℂ) P 1 :=
    Submodule.subset_span ⟨[ij.1], by simp, by simp [wordValue]⟩
  obtain ⟨φ, hφ, h1, he⟩ := exists_normalized_spatial_trace_extension τ hτ htr hfaith
    P hP hg 1 zero_lt_one (fun ij : Fin N × Fin N => P ij.1) hp (fun ij => P ij.2)
  have hs (ij : Fin N × Fin N) : IsSelfAdjoint
      (completedSpatial (τ.gnsStarAlgHom (P ij.1))
        (rightRepresentation τ htr (MulOpposite.op (P ij.2)))) := by
    change star _ = _
    rw [← completedSpatial_star, ← map_star, ← map_star]
    simp only [(hP ij.1).star_eq, ← MulOpposite.op_star, (hP ij.2).star_eq]
  simpa only [he] using functional_moments_mem_vector_closure φ hφ h1 _
    (fun ij => (hs ij).isSymmetric)

/-- A formulation exposing only actual GNS representations and spatial vector moments. -/
theorem exists_faithful_spatial_vector_realization
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1)
    (htr : ∀ a b, τ (a*b) = τ (b*a))
    (hfaith : ∀ a, τ (star a*a) = 0 → a = 0)
    (P : Fin N → A) (hP : ∀ i, IsSelfAdjoint (P i))
    (hg : Tendsto (fun n : ℕ => (Module.finrank ℂ (wordSpace (K := ℂ) P n) : ℝ)^
      ((1 : ℝ)/n)) atTop (𝓝 1)) :
    Function.Injective τ.gnsStarAlgHom ∧
      ∃ ρ : Aᵐᵒᵖ →⋆ₐ[ℂ] (τ.GNS →L[ℂ] τ.GNS), Function.Injective ρ ∧
        (∀ a b, Commute (τ.gnsStarAlgHom a) (ρ b)) ∧
        (fun ij : Fin N × Fin N => (τ (P ij.1 * P ij.2)).re) ∈
          closure (convexHull ℝ {m : Fin N × Fin N → ℝ |
            ∃ ξ : UniformSpace.Completion (TensorProduct ℂ τ.GNS τ.GNS), ‖ξ‖ = 1 ∧
              ∀ ij, m ij = (inner ℂ
                ((TensorProduct.mapL (τ.gnsStarAlgHom (P ij.1))
                  (ρ (MulOpposite.op (P ij.2)))).completion ξ) ξ).re}) := by
  exact ⟨left_injective τ hfaith, rightRepresentation τ htr,
    right_injective τ htr hfaith, left_right_commute τ htr,
    trace_moments_mem_spatial_vector_closure τ hτ htr hfaith P hP hg⟩

end SynchronousBinary.GrowthAnalysis
