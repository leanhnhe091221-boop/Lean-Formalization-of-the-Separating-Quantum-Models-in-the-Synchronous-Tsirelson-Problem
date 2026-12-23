import SynchronousBinary.Shared.Traces.TracialProjectionPairing

/-! Unitary invariance of the actual positive part and its cyclic trace. -/
noncomputable section
namespace SynchronousBinary.TracialPositivePart
open scoped ComplexOrder CStarAlgebra
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem positive_part_conjugate (u : unitary A) (X : A) (hX : IsSelfAdjoint X) :
    ((u:A)*X*star (u:A))⁺=(u:A)*X⁺*star (u:A) := by
  have he : (u:A)*X*star (u:A)=
      (u:A)*X⁺*star (u:A)-(u:A)*X⁻*star (u:A) := by
    rw [←sub_mul,←mul_sub,CFC.posPart_sub_negPart X hX]
  have hz : ((u:A)*X⁺*star (u:A))*((u:A)*X⁻*star (u:A))=0 := by
    calc
      _=(u:A)*X⁺*(star (u:A)*(u:A))*X⁻*star (u:A) := by simp only [mul_assoc]
      _=0 := by rw [Unitary.coe_star_mul_self,mul_one,mul_assoc (u:A),
        CFC.posPart_mul_negPart,mul_zero,zero_mul]
  exact (CFC.posPart_negPart_unique he hz
    (star_right_conjugate_nonneg (CFC.posPart_nonneg X) (u:A))
    (star_right_conjugate_nonneg (CFC.negPart_nonneg X) (u:A))).1

theorem positive_part_trace_conjugate (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (u : unitary A) (X : A) (hX : IsSelfAdjoint X) :
    τ (((u:A)*X*star (u:A))⁺)=τ X⁺ := by
  rw [positive_part_conjugate u X hX,htr ((u:A)*X⁺) (star (u:A)),
    ←mul_assoc,Unitary.coe_star_mul_self,one_mul]

end SynchronousBinary.TracialPositivePart
