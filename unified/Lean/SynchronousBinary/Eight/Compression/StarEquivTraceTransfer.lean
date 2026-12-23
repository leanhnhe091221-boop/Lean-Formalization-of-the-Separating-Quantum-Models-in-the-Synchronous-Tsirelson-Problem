import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

/-! A faithful normalized cyclic functional nonnegative on squares becomes a
positive faithful trace on a represented C-star algebra under a star equivalence. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionCorner
open scoped ComplexOrder
variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
variable [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem transfer_positive_trace (Ψ : A ≃⋆ₐ[ℂ] B) (σ : A →ₗ[ℂ] ℂ)
    (h1 : σ 1=1) (htr : ∀ a b, σ (a*b)=σ (b*a))
    (hpos : ∀ a, 0≤σ (star a*a)) (hf : ∀ a, σ (star a*a)=0 → a=0) :
    ∃ ρ : B →ₚ[ℂ] ℂ, (∀ a, ρ (Ψ a)=σ a) ∧ ρ 1=1 ∧
      (∀ a b, ρ (a*b)=ρ (b*a)) ∧ (∀ a, ρ (star a*a)=0 → a=0) := by
  let f : B →ₗ[ℂ] ℂ := σ.comp Ψ.symm.toAlgEquiv.toLinearEquiv.toLinearMap
  have hfp (b : B) : 0≤f (star b*b) := by
    change 0≤σ (Ψ.symm (star b*b))
    rw [map_mul,map_star]
    exact hpos _
  let ρ : B →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ f (by
    intro b hb
    rw [StarOrderedRing.nonneg_iff] at hb
    induction hb using AddSubmonoid.closure_induction with
    | mem b hb => obtain ⟨a,rfl⟩ := hb; exact hfp a
    | zero => simp
    | add b c _ _ hb hc => simpa only [map_add] using add_nonneg hb hc)
  refine ⟨ρ,?_,?_,?_,?_⟩
  · intro a
    change σ (Ψ.symm (Ψ a))=σ a
    rw [Ψ.symm_apply_apply]
  · change σ (Ψ.symm 1)=1
    rw [map_one,h1]
  · intro a b
    change σ (Ψ.symm (a*b))=σ (Ψ.symm (b*a))
    rw [map_mul Ψ.symm,map_mul Ψ.symm,htr]
  · intro a ha
    apply Ψ.symm.injective
    rw [map_zero]
    change Ψ.symm a=0
    apply hf
    change σ (Ψ.symm (star a*a))=0 at ha
    simpa only [map_mul,map_star] using ha

theorem transfer_scalar_center (Ψ : A ≃⋆ₐ[ℂ] B)
    (hc : ∀ z : A, (∀ a : A, Commute z a) → ∃ c : ℂ, z=c • (1:A)) :
    ∀ z : B, (∀ a : B, Commute z a) → ∃ c : ℂ, z=c • (1:B) := by
  intro z hz
  have hcomm (a : A) : Commute (Ψ.symm z) a := by
    apply Ψ.injective
    change Ψ (Ψ.symm z*a)=Ψ (a*Ψ.symm z)
    rw [map_mul,map_mul,Ψ.apply_symm_apply]
    exact (hz (Ψ a)).eq
  obtain ⟨c,hc⟩ := hc (Ψ.symm z) hcomm
  refine ⟨c,?_⟩
  have he := congrArg Ψ hc
  simpa only [Ψ.apply_symm_apply,map_smul,map_one] using he

end SynchronousBinary.ProjectionCorner
