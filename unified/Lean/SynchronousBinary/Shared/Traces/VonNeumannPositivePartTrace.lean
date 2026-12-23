import SynchronousBinary.Shared.Traces.TracialProjectionPairing
import SynchronousBinary.Shared.Traces.VonNeumannCStarOrder
import SynchronousBinary.Shared.Traces.OperatorSupportOrder

/-! The positive-part trace is a maximum over actual projections, and is
Lipschitz in operator norm with constant equal to the total trace mass. -/
noncomputable section
namespace SynchronousBinary.TracialPositivePart
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder OperatorSupport
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma positive_support_mul (M : VonNeumannAlgebra H)
    (X : M.toStarSubalgebra) (hX : IsSelfAdjoint X) :
    support M X⁺*X=X⁺ := by
  have hEF : support M X⁺*support M X⁻=0 := by
    apply Subtype.ext
    exact leftSupport_orthogonal ((X⁺ : M.toStarSubalgebra) : H →L[ℂ] H)
      ((X⁻ : M.toStarSubalgebra) : H →L[ℂ] H)
      ((CFC.posPart_nonneg X).isSelfAdjoint.map M.toStarSubalgebra.subtype)
      (congrArg Subtype.val (CFC.posPart_mul_negPart X))
  have hEN : support M X⁺*X⁻=0 := by
    rw [←support_mul M X⁻,←mul_assoc,hEF,zero_mul]
  calc
    _=support M X⁺*(X⁺-X⁻) := by rw [CFC.posPart_sub_negPart X hX]
    _=X⁺ := by rw [mul_sub,support_mul,hEN,sub_zero]

theorem positive_part_trace_maximum (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (X : M.toStarSubalgebra) (hX : IsSelfAdjoint X) :
    ∃ P : M.toStarSubalgebra, IsStarProjection P ∧ P*X=X⁺ ∧
      (∀ Q : M.toStarSubalgebra, IsStarProjection Q → (τ (Q*X)).re≤(τ X⁺).re) := by
  exact ⟨support M X⁺,support_isProjection M X⁺,positive_support_mul M X hX,
    fun Q hQ => projection_pairing_le_posPart τ htr Q X hQ hX⟩

theorem positive_part_trace_sub_le (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (X Y : M.toStarSubalgebra) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    (τ X⁺).re-(τ Y⁺).re≤(τ 1).re*‖X-Y‖ := by
  obtain ⟨P,hP,hPX,_⟩ := positive_part_trace_maximum M τ htr X hX
  have hy := projection_pairing_le_posPart τ htr P Y hP hY
  have he := (le_abs_self (τ (P*(X-Y))).re).trans
    (projection_pairing_abs_le τ htr P (X-Y) hP (hX.sub hY))
  simp only [mul_sub,map_sub,Complex.sub_re,hPX] at he
  linarith

theorem positive_part_trace_lipschitz (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (X Y : M.toStarSubalgebra) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    |(τ X⁺).re-(τ Y⁺).re|≤(τ 1).re*‖X-Y‖ := by
  have hu := positive_part_trace_sub_le M τ htr X Y hX hY
  have hl := positive_part_trace_sub_le M τ htr Y X hY hX
  rw [norm_sub_rev Y X] at hl
  exact abs_le.mpr ⟨by linarith,hu⟩

theorem positive_part_trace_mono (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (X Y : M.toStarSubalgebra) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hXY : X≤Y) : (τ X⁺).re≤(τ Y⁺).re := by
  obtain ⟨P,hP,hPX,_⟩ := positive_part_trace_maximum M τ htr X hX
  rw [←hPX]
  exact (projection_pairing_mono τ htr P X Y hP hXY).trans
    (projection_pairing_le_posPart τ htr P Y hP hY)

end SynchronousBinary.TracialPositivePart
