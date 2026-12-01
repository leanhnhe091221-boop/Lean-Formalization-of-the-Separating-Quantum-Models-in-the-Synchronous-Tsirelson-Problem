import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Tactic

/-! Variational bounds for pairing a self-adjoint element with a projection.
The constants depend only on the mass of the trace, not on the algebra. -/
noncomputable section
namespace SynchronousBinary.TracialPositivePart
open scoped ComplexOrder CStarAlgebra
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma projection_pairing_eq_compression (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (P X : A) (hP : IsStarProjection P) :
    τ (P*X)=τ (P*X*P) := by
  rw [htr (P*X) P,←mul_assoc,hP.isIdempotentElem.eq]

lemma projection_pairing_nonneg (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (P X : A)
    (hP : IsStarProjection P) (hX : 0≤X) : 0≤(τ (P*X)).re := by
  rw [projection_pairing_eq_compression τ htr P X hP]
  have hp : 0≤P*X*P := by
    simpa only [hP.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg hX P
  exact (Complex.nonneg_iff.mp (τ.map_nonneg hp)).1

lemma projection_pairing_mono (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (P X Y : A)
    (hP : IsStarProjection P) (hXY : X≤Y) : (τ (P*X)).re≤(τ (P*Y)).re := by
  have h := projection_pairing_nonneg τ htr P (Y-X) hP (sub_nonneg.mpr hXY)
  simpa only [mul_sub,map_sub,Complex.sub_re,sub_nonneg] using h

lemma projection_pairing_le (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (P X : A)
    (hP : IsStarProjection P) (hX : 0≤X) : (τ (P*X)).re≤(τ X).re := by
  have h := projection_pairing_nonneg τ htr (1-P) X hP.one_sub hX
  simpa only [sub_mul,one_mul,map_sub,Complex.sub_re,sub_nonneg] using h

lemma projection_pairing_le_posPart (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (P X : A)
    (hP : IsStarProjection P) (hX : IsSelfAdjoint X) :
    (τ (P*X)).re≤(τ X⁺).re := by
  have hp := projection_pairing_le τ htr P X⁺ hP (CFC.posPart_nonneg X)
  have hn := projection_pairing_nonneg τ htr P X⁻ hP (CFC.negPart_nonneg X)
  nth_rw 1 [←CFC.posPart_sub_negPart X hX]
  simp only [mul_sub,map_sub,Complex.sub_re]
  linarith

lemma projection_pairing_abs_le (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (P X : A)
    (hP : IsStarProjection P) (hX : IsSelfAdjoint X) :
    |(τ (P*X)).re|≤(τ 1).re*‖X‖ := by
  have upper (Y : A) (hY : IsSelfAdjoint Y) : (τ (P*Y)).re≤(τ 1).re*‖Y‖ := by
    have horder : Y≤(‖Y‖:ℂ) • (1:A) := by
      simpa only [Algebra.algebraMap_eq_smul_one,Complex.coe_smul] using
        hY.le_algebraMap_norm_self
    have h := projection_pairing_mono τ htr P Y ((‖Y‖:ℂ) • (1:A)) hP horder
    have ht : (τ P).re≤(τ 1).re := (Complex.le_def.mp (τ.monotone hP.le_one)).1
    simp only [mul_smul_comm,mul_one,map_smul,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
    exact h.trans (by nlinarith [norm_nonneg Y])
  have hu := upper X hX
  have hl := upper (-X) hX.neg
  simp only [mul_neg,map_neg,Complex.neg_re,norm_neg] at hl
  exact abs_le.mpr ⟨by linarith,hu⟩

end SynchronousBinary.TracialPositivePart
