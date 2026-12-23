import SynchronousBinary.Eight.Clocks.ClockOrbitReturn
import SynchronousBinary.Eight.Compression.PairSpectralColumns

/-! The return unitary disappears from the endpoint columns: their scalar
coefficients are zero and one, so only the return range projection matters. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockDynamics
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem transition_orbit_range (n : ℕ) (U L V₀ V₁ : A) (hV : V₀*U=V₁) :
    V₁*(U^n*L*star (U^n))*star V₁=
      V₀*(U^(n+1)*L*star (U^(n+1)))*star V₀ := by
  rw [←hV]
  simp only [pow_succ',star_mul]
  noncomm_ring

theorem endpoint_return_columns (n : ℕ) (U L V₀ V₁ : A)
    (hQ : IsStarProjection (U^n*L*star (U^n))) (hV : V₀*U=V₁)
    (hreturn : U^(n+1)*L*star (U^(n+1))=L) :
    let Q := U^n*L*star (U^n)
    (Real.sqrt ((1+(1:ℝ))/2) • Q+Real.sqrt ((1-(1:ℝ))/2) • (V₁*Q))*
      star (Real.sqrt ((1+(1:ℝ))/2) • Q+Real.sqrt ((1-(1:ℝ))/2) • (V₁*Q))=Q ∧
    (Real.sqrt ((1-(1:ℝ))/2) • Q+Real.sqrt ((1+(1:ℝ))/2) • (V₁*Q))*
      star (Real.sqrt ((1-(1:ℝ))/2) • Q+Real.sqrt ((1+(1:ℝ))/2) • (V₁*Q))=
        V₀*L*star V₀ := by
  dsimp only
  norm_num only [add_self_div_two,sub_self,zero_div,Real.sqrt_one,Real.sqrt_zero,
    zero_smul,one_smul,add_zero,zero_add]
  constructor
  · rw [hQ.isSelfAdjoint.star_eq,hQ.isIdempotentElem.eq]
  · rw [star_mul,hQ.isSelfAdjoint.star_eq,←mul_assoc,
      mul_assoc V₁,hQ.isIdempotentElem.eq,transition_orbit_range n U L V₀ V₁ hV,hreturn]

end SynchronousBinary.ClockDynamics
