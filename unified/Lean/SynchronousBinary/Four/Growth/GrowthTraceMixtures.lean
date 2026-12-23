import SynchronousBinary.Four.Growth.GrowthTraceAugmented
import SynchronousBinary.Shared.Projections.VectorStateMixtures

/-! Explicit spatial approximations of the specified trace, including both marginals. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
variable {N : ℕ}
open FourWordSpan Filter Topology TracialGNS
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem exists_spatial_trace_mixtures
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1)
    (htr : ∀ a b, τ (a*b) = τ (b*a))
    (hfaith : ∀ a, τ (star a*a) = 0 → a = 0)
    (P : Fin N → A) (hP : ∀ i, IsSelfAdjoint (P i))
    (hg : Tendsto (fun n : ℕ => (Module.finrank ℂ (wordSpace (K := ℂ) P n) : ℝ)^
      ((1 : ℝ)/n)) atTop (𝓝 1)) :
    ∃ ρ : Aᵐᵒᵖ →⋆ₐ[ℂ] (τ.GNS →L[ℂ] τ.GNS), Function.Injective ρ ∧
      (∀ a b, Commute (τ.gnsStarAlgHom a) (ρ b)) ∧
      ∀ ε : ℝ, 0 < ε →
      ∃ (J : Type) (_ : Fintype J) (w : J → ℝ)
        (ξ : J → UniformSpace.Completion (TensorProduct ℂ τ.GNS τ.GNS)),
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, ‖ξ j‖ = 1) ∧
        let Q : Option (Fin N) → A := Option.elim' 1 P
        ∀ ik : Option (Fin N) × Option (Fin N),
          |(∑ j, w j * (inner ℂ
            ((TensorProduct.mapL (τ.gnsStarAlgHom (Q ik.1))
              (ρ (MulOpposite.op (Q ik.2)))).completion (ξ j)) (ξ j)).re) -
              (τ (Q ik.1 * Q ik.2)).re| < ε := by
  refine ⟨rightRepresentation τ htr, right_injective τ htr hfaith,
    left_right_commute τ htr, fun ε hε => ?_⟩
  exact exists_finite_vector_mixture _ _
    (trace_augmented_moments_mem_spatial_vector_closure τ hτ htr hfaith P hP hg) ε hε

end SynchronousBinary.GrowthAnalysis
