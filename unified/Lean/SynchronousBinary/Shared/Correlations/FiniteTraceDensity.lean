import SynchronousBinary.Shared.Correlations.FiniteDimensionalGNS
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-! A positive trace on a finite-dimensional C-star algebra has a central positive
density relative to any faithful positive trace. No classification of matrix blocks is used. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary
open scoped ComplexOrder CStarAlgebra
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [FiniteDimensional ℂ A]

def positiveLinearMapOfStarSquares (L : A →ₗ[ℂ] ℂ)
    (hL : ∀ a, 0≤L (star a*a)) : A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ L (by
    intro a ha
    rw [StarOrderedRing.nonneg_iff] at ha
    induction ha using AddSubmonoid.closure_induction with
    | mem a ha => obtain ⟨b,rfl⟩ := ha; exact hL b
    | zero => simp
    | add a b _ _ ha hb => simpa only [map_add] using add_nonneg ha hb)

theorem finite_trace_density (σ τ : A →ₚ[ℂ] ℂ)
    (hσ : ∀ a b, σ (a*b)=σ (b*a)) (hτ : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, σ (star a*a)=0 → a=0) :
    ∃ D : A, 0≤D ∧ (∀ a, Commute D a) ∧ ∀ a, σ (D*a)=τ a := by
  let F : A →ₗ[ℂ] Module.Dual ℂ A :=
    { toFun := fun a => σ.toLinearMap.comp ((LinearMap.mul ℂ A) a)
      map_add' := by intros; ext; simp [add_mul]
      map_smul' := by intros; ext; simp }
  have hinj : Function.Injective F := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro a ha
    apply hfaith a
    have hh := congrArg (fun f : Module.Dual ℂ A => f (star a)) ha
    change σ (a*star a)=0 at hh
    rwa [hσ] at hh
  have hsurj : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq.symm)).mp hinj
  obtain ⟨D,hD⟩ := hsurj τ.toLinearMap
  have he (a : A) : σ (D*a)=τ a := congrArg (fun f : Module.Dual ℂ A => f a) hD
  have hsep (a b : A) (h : ∀ x, σ (a*x)=σ (b*x)) : a=b :=
    hinj (LinearMap.ext h)
  have hself : IsSelfAdjoint D := by
    apply hsep
    intro a
    calc
      σ (star D*a) = star (σ (star a*D)) := by rw [← map_star,star_mul,star_star]
      _ = star (σ (D*star a)) := by rw [hσ]
      _ = τ a := by rw [he,map_star,star_star]
      _ = σ (D*a) := (he a).symm
  have hc (a : A) : Commute D a := by
    apply hsep
    intro x
    calc
      σ (D*a*x) = τ (a*x) := by rw [mul_assoc,he]
      _ = τ (x*a) := hτ a x
      _ = σ (D*x*a) := by rw [mul_assoc,he]
      _ = σ (a*D*x) := by rw [hσ (D*x) a,mul_assoc]
  have hp : 0≤D := by
    let N := D⁻
    have hN : 0≤N := CFC.negPart_nonneg D
    have hprod : D*N= -(N*N) := by
      nth_rw 1 [← CFC.posPart_sub_negPart D hself]
      rw [sub_mul,CFC.posPart_mul_negPart,zero_sub]
    have hnonneg : 0≤σ (N*N) := by
      simpa only [hN.isSelfAdjoint.star_eq] using σ.map_nonneg (star_mul_self_nonneg N)
    have hnonpos : σ (N*N)≤0 := by
      have hh := τ.map_nonneg hN
      rw [← he N,hprod,map_neg] at hh
      exact neg_nonneg.mp hh
    have hz : N=0 := hfaith N (by
      rw [hN.isSelfAdjoint.star_eq]
      exact le_antisymm hnonpos hnonneg)
    exact (CFC.negPart_eq_zero_iff D hself).mp hz
  exact ⟨D,hp,hc,he⟩

end SynchronousBinary
