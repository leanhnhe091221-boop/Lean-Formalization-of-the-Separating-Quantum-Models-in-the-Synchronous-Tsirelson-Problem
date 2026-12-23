import SynchronousBinary.Shared.Projections.FiniteSpectralBlockCancellation
import SynchronousBinary.Shared.Traces.TracialProjectionPairing
import SynchronousBinary.Shared.Projections.SpectralExpansionDefinitions

/-! Cyclic trace identities identifying the actual Sylvester coefficient. -/
noncomputable section
namespace SynchronousBinary.FiniteSpectral
open scoped ComplexOrder CStarAlgebra BigOperators
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype I]

lemma trace_smul_real (τ : A →ₚ[ℂ] ℂ) (r : ℝ) (X : A) :
    τ (r • X)=(r:ℂ)*τ X := by
  rw [←Complex.coe_smul,map_smul,smul_eq_mul]

lemma cross_corner_zero (E X : A) (hE : IsStarProjection E) (hX : E*X+X*E=X) :
    E*X*E=0 := by
  have hh := congrArg (fun Y => E*Y) hX
  have he : E*(E*X)=E*X := by rw [←mul_assoc,hE.isIdempotentElem.eq]
  rw [mul_add,he,←mul_assoc] at hh
  exact add_eq_left.mp hh

lemma trace_cross_corner_zero (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (E X : A) (hE : IsStarProjection E) (hX : E*X+X*E=X) : τ (E*X)=0 := by
  rw [TracialPositivePart.projection_pairing_eq_compression τ htr E X hE,
    cross_corner_zero E X hE hX,map_zero]

lemma trace_diagonalPart (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (E U : A) (hE : IsStarProjection E) : τ (E*diagonalPart E U)=τ (E*U) := by
  have hEF : E*(1-E)=0 := by rw [mul_sub,mul_one,hE.isIdempotentElem.eq,sub_self]
  have he : E*diagonalPart E U=E*U*E := by
    dsimp [diagonalPart]
    rw [mul_add,←mul_assoc,←mul_assoc,hE.isIdempotentElem.eq,
      ←mul_assoc E,←mul_assoc E,hEF,zero_mul,zero_mul,add_zero]
  rw [he,←TracialPositivePart.projection_pairing_eq_compression τ htr E U hE]

lemma pair_commutator_trace (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (E X Y U : A) (hEX : E*X=X) (hEY : E*Y=0) (hXE : X*E=0) (hYE : Y*E=Y)
    (hxy : τ (X*U)=τ (Y*U)) : τ (E*((X-Y)*U-U*(X-Y)))=2*τ (X*U) := by
  have h₁ : E*((X-Y)*U)=X*U := by rw [←mul_assoc,mul_sub,hEX,hEY,sub_zero]
  have h₂ : τ (E*(U*(X-Y)))= -τ (Y*U) := by
    rw [←mul_assoc,htr (E*U) (X-Y),←mul_assoc,sub_mul,hXE,hYE,zero_sub,neg_mul,map_neg]
  rw [mul_sub,map_sub,h₁,h₂,←hxy]
  ring

lemma block_square_trace (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (P Q U : A) (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hU : IsSelfAdjoint U) :
    τ (star (P*U*Q)*(P*U*Q))=τ (P*U*Q*U) := by
  have he : star (P*U*Q)*(P*U*Q)=Q*U*P*U*Q := by
    rw [star_mul,star_mul,hP.isSelfAdjoint.star_eq,hQ.isSelfAdjoint.star_eq,hU.star_eq]
    calc
      _=Q*U*(P*P)*U*Q := by simp only [mul_assoc]
      _=_ := by rw [hP.isIdempotentElem.eq]
  rw [he,htr (Q*U*P*U) Q]
  have hh : Q*(Q*U*P*U)=Q*U*P*U := by
    rw [←mul_assoc,←mul_assoc,←mul_assoc,hQ.isIdempotentElem.eq]
  rw [hh]
  simpa only [mul_assoc] using htr (Q*U) (P*U)

lemma spectral_pair_trace (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (ν : I → ℝ) (U : A) (hU : IsSelfAdjoint U)
    (i j : I) (hi : 0<ν i) (hj : ν j<0) :
    τ (positiveProjection e ν*
      (((ν i-ν j)⁻¹ • (e i*U*e j-e j*U*e i))*U-
        U*((ν i-ν j)⁻¹ • (e i*U*e j-e j*U*e i))))=
      ((ν i-ν j)⁻¹:ℝ)*2*τ (star (e i*U*e j)*(e i*U*e j)) := by
  let E := positiveProjection e ν
  have hj' : ¬0<ν j := not_lt_of_ge hj.le
  have hEi : E*e i=e i := (positive_projection e he horth ν i).trans (if_pos hi)
  have hiE : e i*E=e i := (projection_positive e he horth ν i).trans (if_pos hi)
  have hEj : E*e j=0 := (positive_projection e he horth ν j).trans (if_neg hj')
  have hjE : e j*E=0 := (projection_positive e he horth ν j).trans (if_neg hj')
  have hEX : E*(e i*U*e j)=e i*U*e j := by rw [←mul_assoc,←mul_assoc,hEi]
  have hEY : E*(e j*U*e i)=0 := by rw [←mul_assoc,←mul_assoc,hEj,zero_mul,zero_mul]
  have hXE : (e i*U*e j)*E=0 := by rw [mul_assoc,hjE,mul_zero]
  have hYE : (e j*U*e i)*E=e j*U*e i := by rw [mul_assoc,hiE]
  have hxy : τ ((e i*U*e j)*U)=τ ((e j*U*e i)*U) := by
    simpa only [mul_assoc] using htr (e i*U) (e j*U)
  rw [smul_mul_assoc,mul_smul_comm,←smul_sub,mul_smul_comm,trace_smul_real]
  rw [pair_commutator_trace τ htr E _ _ U hEX hEY hXE hYE hxy,
    ←block_square_trace τ htr (e i) (e j) U (he i) (he j) hU]
  push_cast
  ring

end SynchronousBinary.FiniteSpectral
