import SynchronousBinary.Tsirelson.ResponseAlgebra
import SynchronousBinary.VonNeumannPositivePartTrace
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-! The uniform trace estimates for the moving minimum in §12. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open scoped ComplexOrder CStarAlgebra

section Uniform
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (τ : A →ₚ[ℂ] ℂ) (cyc : ∀ X Y, τ (X*Y) = τ (Y*X))

include cyc

theorem sandwich_bound (Z G : A) (hz : IsSelfAdjoint Z) (hg : IsSelfAdjoint G) :
    |(τ (G * (Z * Z))).re| ≤ ‖G‖ * (τ (Z * Z)).re := by
  have aux (X : A) (hX : IsSelfAdjoint X) :
      (τ (X * (Z * Z))).re ≤ ‖X‖ * (τ (Z * Z)).re := by
    have horder : X ≤ (‖X‖ : ℂ) • (1:A) := by
      simpa only [Algebra.algebraMap_eq_smul_one,Complex.coe_smul] using hX.le_algebraMap_norm_self
    have h := (Complex.le_def.mp (τ.monotone
      (star_left_conjugate_le_conjugate horder Z))).1
    change (τ (star Z * X * Z)).re ≤ (τ (star Z * ((‖X‖ : ℂ) • (1:A)) * Z)).re at h
    rw [← mul_assoc, cyc]
    simpa only [hz.star_eq, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      map_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_assoc] using h
  have hl := aux (-G) hg.neg
  rw [neg_mul,map_neg,Complex.neg_re,norm_neg] at hl
  exact abs_le.mpr ⟨neg_le.mp hl,aux G hg⟩

/-- The full linear term at a stationary projection is of second order.
The constant is independent of both rank and ambient algebra. -/
theorem stationary_linear_bound (R P G : A) (hr : IsStarProjection R)
    (hp : IsStarProjection P) (hg : IsSelfAdjoint G) (hc : G * R = R * G) :
    |(τ (G * (P-R))).re| ≤ ‖G‖ * (τ ((P-R)*(P-R))).re := by
  let U := 1 - (R + R)
  have hU : star U = U := by
    simp only [U, star_sub, star_one, star_add, hr.isSelfAdjoint.star_eq]
  have hu : U ∈ unitary A := by
    constructor <;> rw [hU] <;> unfold U <;> noncomm_ring [hr.isIdempotentElem.eq]
  have hgu : IsSelfAdjoint (G * U) := by
    rw [isSelfAdjoint_iff, star_mul, hU, hg.star_eq]
    unfold U
    rw [sub_mul, add_mul, one_mul, mul_sub, mul_add, mul_one, hc]
  let Z := P - R
  have he : U*(Z*Z) = Z + R*Z*R + R*Z*R - R*Z - Z*R := by
    have hrr (x : A) : R * (R*x) = R*x := by rw [←mul_assoc,hr.isIdempotentElem.eq]
    unfold U Z
    noncomm_ring [hr.isIdempotentElem.eq, hp.isIdempotentElem.eq, hrr]
  have ht : τ (G * (R*Z*R)) = τ (G * (R*Z)) := by
    rw [← mul_assoc G (R*Z), cyc _ R, ← mul_assoc, ← hc,
      mul_assoc G R (R*Z), ← mul_assoc R R, hr.isIdempotentElem.eq]
  have hs : τ (G * (Z*R)) = τ (G * (R*Z)) := by
    rw [← mul_assoc G Z, cyc _ R, ← mul_assoc, ← hc, mul_assoc]
  have hf : τ ((G*U) * (Z*Z)) = τ (G*Z) := by
    rw [mul_assoc G U, he]
    simp only [mul_add,mul_sub,map_add,map_sub,ht,hs]
    abel
  have hb := sandwich_bound τ cyc Z (G*U) (hp.isSelfAdjoint.sub hr.isSelfAdjoint) hgu
  rwa [hf, CStarRing.norm_mul_mem_unitary G hu] at hb

end Uniform

section Corner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The absolute-value comparison for arbitrary tracial tuples, with the
positive support as an attaining projection. -/
theorem absolute_variational_normal (N : VonNeumannAlgebra H)
    (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (cyc : ∀ X Y, τ (X*Y) = τ (Y*X))
    (X : N.toStarSubalgebra) (hx : IsSelfAdjoint X) :
    IsGreatest ((fun Q => (τ (Q*X)).re - (τ X).re/2) ''
      {Q : N.toStarSubalgebra | IsStarProjection Q}) ((τ (CFC.abs X)).re/2) := by
  obtain ⟨P,hP,he,hmax⟩ := TracialPositivePart.positive_part_trace_maximum N τ cyc X hx
  have hvalue : (τ (CFC.abs X)).re/2 = (τ X⁺).re - (τ X).re/2 := by
    have h := congrArg (fun x => (τ x).re) (CFC.posPart_sub_negPart X hx)
    simp only [map_sub,Complex.sub_re] at h
    rw [← CFC.posPart_add_negPart X hx, map_add, Complex.add_re]
    linarith
  rw [hvalue]
  refine ⟨⟨P,hP,by dsimp only; rw [he]⟩, ?_⟩
  rintro _ ⟨Q,hQ,rfl⟩
  exact sub_le_sub (hmax Q hQ) (le_refl _)

end Corner
end SynchronousBinary.Tsirelson.Response
