import SynchronousBinary.Shared.Traces.TracialGNSRight
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Analysis.SpecificLimits.Basic

/-! The actual bounded-sequence / trace-two-null quotient for a fixed
tracial C-star algebra, as needed for the hyperfinite-factor ultrapower. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.TracialUltrapower
open Filter
open scoped Topology ComplexOrder
variable {ι A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def boundedAlgebra (ι A : Type*) [CStarAlgebra A] : StarSubalgebra ℂ (ι → A) where
  carrier a := ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖a i‖ ≤ C
  zero_mem' := ⟨0,le_rfl,fun _ => by simp⟩
  one_mem' := ⟨‖(1:A)‖,norm_nonneg _,fun _ => le_rfl⟩
  add_mem' := by
    rintro a b ⟨C,hC,ha⟩ ⟨D,hD,hb⟩
    exact ⟨C+D,add_nonneg hC hD,fun i => (norm_add_le _ _).trans (add_le_add (ha i) (hb i))⟩
  mul_mem' := by
    rintro a b ⟨C,hC,ha⟩ ⟨D,hD,hb⟩
    exact ⟨C*D,mul_nonneg hC hD,fun i => (norm_mul_le _ _).trans
      (mul_le_mul (ha i) (hb i) (norm_nonneg _) hC)⟩
  algebraMap_mem' := by
    intro z
    exact ⟨‖algebraMap ℂ A z‖,norm_nonneg _,fun _ => le_rfl⟩
  star_mem' := by
    rintro a ⟨C,hC,ha⟩
    exact ⟨C,hC,fun i => by simpa only [Pi.star_apply,norm_star] using ha i⟩

abbrev BoundedSequence (ι A : Type*) [CStarAlgebra A] := boundedAlgebra ι A

theorem BoundedSequence.bound (a : BoundedSequence ι A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖a.val i‖ ≤ C := a.property

theorem traceTwoNorm_mul_left (τ : A →ₚ[ℂ] ℂ) (a b : A) :
    ‖τ.toPreGNS (a*b)‖ ≤ ‖a‖ * ‖τ.toPreGNS b‖ := by
  have h := (τ.leftMulMapPreGNS a).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _) (τ.toPreGNS b)
  simpa using h

def nullIdeal (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (L : Filter ι) : Ideal (BoundedSequence ι A) where
  carrier a := Tendsto (fun i => ‖τ.toPreGNS (a.val i)‖) L (𝓝 0)
  zero_mem' := by
    change Tendsto (fun _ : ι => ‖τ.toPreGNS (0:A)‖) L (𝓝 0)
    simpa only [map_zero,norm_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ)) L (𝓝 0))
  add_mem' := by
    intro a b ha hb
    have hs := ha.add hb
    rw [zero_add] at hs
    apply squeeze_zero (fun _ => norm_nonneg _) _ hs
    intro i
    change ‖τ.toPreGNS (a.val i+b.val i)‖ ≤ _
    rw [map_add]
    exact norm_add_le _ _
  smul_mem' := by
    intro b a ha
    obtain ⟨C,hC,hb⟩ := BoundedSequence.bound b
    have hs := ha.const_mul C
    rw [mul_zero] at hs
    apply squeeze_zero (fun _ => norm_nonneg _) _ hs
    intro i
    exact (traceTwoNorm_mul_left τ (b.val i) (a.val i)).trans
      (mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _))

instance nullIdeal_twoSided (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (L : Filter ι) : (nullIdeal τ htr L).IsTwoSided where
  mul_mem_of_left b ha := by
    rename_i a
    change Tendsto (fun i => ‖τ.toPreGNS (a.val i)‖) L (𝓝 0) at ha
    obtain ⟨C,hC,hb⟩ := BoundedSequence.bound b
    have hs := ha.const_mul C
    rw [mul_zero] at hs
    apply squeeze_zero (fun _ => norm_nonneg _) _ hs
    intro i
    exact (TracialGNS.preGNS_norm_mul_right τ htr (b.val i) (a.val i)).trans
      (mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _))

theorem nullIdeal_star (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (L : Filter ι) (a : BoundedSequence ι A) (ha : a ∈ nullIdeal τ htr L) :
    star a ∈ nullIdeal τ htr L := by
  change Tendsto (fun i => ‖τ.toPreGNS (a.val i)‖) L (𝓝 0) at ha
  change Tendsto (fun i => ‖τ.toPreGNS (star (a.val i))‖) L (𝓝 0)
  simpa only [TracialGNS.preGNS_norm_star τ htr] using ha

abbrev TraceQuotient (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a)) (L : Filter ι) :=
  BoundedSequence ι A ⧸ nullIdeal τ htr L

def quotientMk (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a)) (L : Filter ι) :
    BoundedSequence ι A →+* TraceQuotient τ htr L := Ideal.Quotient.mk _

variable (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a)) (L : Filter ι)

theorem quotientMk_surjective : Function.Surjective (quotientMk τ htr L) :=
  Ideal.Quotient.mk_surjective

theorem quotientMk_eq_zero_iff (a : BoundedSequence ι A) :
    quotientMk τ htr L a=0 ↔ Tendsto (fun i => ‖τ.toPreGNS (a.val i)‖) L (𝓝 0) :=
  Ideal.Quotient.eq_zero_iff_mem

theorem quotientMk_eq_iff (a b : BoundedSequence ι A) :
    quotientMk τ htr L a=quotientMk τ htr L b ↔
      Tendsto (fun i => ‖τ.toPreGNS (a.val i-b.val i)‖) L (𝓝 0) := Ideal.Quotient.eq

instance quotientStar : Star (TraceQuotient τ htr L) where
  star := Quotient.lift (fun a => quotientMk τ htr L (star a)) (by
    intro a b hab
    apply Ideal.Quotient.eq.mpr
    rw [← star_sub a b]
    exact nullIdeal_star τ htr L (a-b) ((Submodule.quotientRel_def _).mp hab))

@[simp] theorem quotientMk_star (a : BoundedSequence ι A) :
    star (quotientMk τ htr L a)=quotientMk τ htr L (star a) := rfl

instance quotientStarRing : StarRing (TraceQuotient τ htr L) where
  star_involutive x := by
    obtain ⟨a,rfl⟩ := quotientMk_surjective τ htr L x
    simp only [quotientMk_star,star_star]
  star_mul x y := by
    obtain ⟨a,rfl⟩ := quotientMk_surjective τ htr L x
    obtain ⟨b,rfl⟩ := quotientMk_surjective τ htr L y
    rw [← map_mul,quotientMk_star,star_mul,map_mul,quotientMk_star,quotientMk_star]
  star_add x y := by
    obtain ⟨a,rfl⟩ := quotientMk_surjective τ htr L x
    obtain ⟨b,rfl⟩ := quotientMk_surjective τ htr L y
    rw [← map_add,quotientMk_star,star_add,map_add,quotientMk_star,quotientMk_star]

instance quotientStarModule : StarModule ℂ (TraceQuotient τ htr L) where
  star_smul z x := by
    obtain ⟨a,rfl⟩ := quotientMk_surjective τ htr L x
    change quotientMk τ htr L (star (z • a)) = quotientMk τ htr L (star z • star a)
    rw [star_smul]

def quotientStarAlgHom : BoundedSequence ι A →⋆ₐ[ℂ] TraceQuotient τ htr L where
  __ := quotientMk τ htr L
  commutes' _ := rfl
  map_star' a := (quotientMk_star τ htr L a).symm

theorem quotient_one_ne_zero [L.NeBot] (hτ : τ 1=1) :
    (1 : TraceQuotient τ htr L) ≠ 0 := by
  intro he
  have h := (quotientMk_eq_zero_iff τ htr L 1).mp (by simpa only [map_one] using he)
  have hone : ‖τ.toPreGNS 1‖ = 1 := by
    simp [PositiveLinearMap.preGNS_norm_def,hτ]
  change Tendsto (fun _ : ι => ‖τ.toPreGNS 1‖) L (𝓝 0) at h
  simp only [hone] at h
  exact zero_ne_one (tendsto_nhds_unique h tendsto_const_nhds)


end SynchronousBinary.TracialUltrapower
