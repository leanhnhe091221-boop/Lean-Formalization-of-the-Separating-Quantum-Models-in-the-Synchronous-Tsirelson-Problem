import SynchronousBinary.Shared.Projections.ProjectionPairCompletion

/-! Pulling the actual residual endpoint back to the positive corner preserves its trace. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem pair_endpoint_pullback (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (E F A₀ Y V R : A) (hE : IsStarProjection E) (hF : IsStarProjection F)
    (hEA : E*A₀=A₀) (hi : star V*V=E) (hf : V*star V=F)
    (hY : V*A₀*star V=Y) (hR : IsStarProjection R) (hYR : Y*R=R) :
    let L := star V*R*V
    IsStarProjection L ∧ L≤E ∧ A₀*L=L ∧ τ L=τ R ∧ V*L*star V=R := by
  let L := star V*R*V
  have hVE : V*E=V := by rw [←hi]; exact triple_of_initial_projection V (hi.symm ▸ hE)
  have hFV : F*V=V := by rw [←hf,mul_assoc,hi,hVE]
  have hEV : E*star V=star V := by simpa only [star_mul,hE.isSelfAdjoint.star_eq] using congrArg star hVE
  have hFY : F*Y=Y := by rw [←hY,←mul_assoc,←mul_assoc,hFV]
  have hFR : F*R=R := by
    calc
      _=F*(Y*R) := by rw [hYR]
      _=R := by rw [←mul_assoc,hFY,hYR]
  have hRF : R*F=R := by simpa only [star_mul,hF.isSelfAdjoint.star_eq,hR.isSelfAdjoint.star_eq] using congrArg star hFR
  have hL : IsStarProjection L := by
    constructor
    · change (star V*R*V)*(star V*R*V)=star V*R*V
      calc
        _=star V*(R*(V*star V)*R)*V := by noncomm_ring
        _=_ := by rw [hf,hRF,hR.isIdempotentElem.eq]
    · change star (star V*R*V)=star V*R*V
      simp only [star_mul,star_star,hR.isSelfAdjoint.star_eq,mul_assoc]
  have hEL : E*L=L := by dsimp [L]; rw [←mul_assoc,←mul_assoc,hEV]
  have hAV : A₀*star V=star V*Y := by
    calc
      _=(star V*V)*A₀*star V := by rw [hi,hEA]
      _=star V*(V*A₀*star V) := by noncomm_ring
      _=star V*Y := by rw [hY]
  refine ⟨hL,(hL.le_iff_mul_eq_right hE).mpr hEL,?_,?_,?_⟩
  · change A₀*(star V*R*V)=star V*R*V
    rw [←mul_assoc,←mul_assoc,hAV,mul_assoc (star V),hYR]
  · change τ (star V*R*V)=τ R
    rw [htr,←mul_assoc,hf,hFR]
  · change V*(star V*R*V)*star V=R
    calc
      _=(V*star V)*R*(V*star V) := by noncomm_ring
      _=R := by rw [hf,hFR,hRF]

end SynchronousBinary.ProjectionDifference
