import SynchronousBinary.Shared.Traces.DiffuseProjectionTraceRange
import SynchronousBinary.Shared.Traces.VonNeumannSupportTrace

/-! The same-trace supported replacement exists, from diffuseness and normality.
The range support, trace comparison and enlargement are all proved rather than supplied as witnesses. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.VonNeumannProjection
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 1000000 in
theorem exists_supported_replacement (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ X Y, τ (X*Y)=τ (Y*X))
    (hdiff : Diffuse M) (hnormal : NormalOnProjections M τ)
    (D G : M.toStarSubalgebra) (hD : IsStarProjection D) (hG : IsStarProjection G)
    (htrace : (τ G).re≤(τ D).re) :
    ∃ E : M.toStarSubalgebra, IsStarProjection E ∧ E≤D ∧ τ E=τ G ∧ E*G=D*G ∧
      (Real.sqrt (τ (star (G-E)*(G-E))).re)^2=2*(τ ((1-D)*G)).re := by
  obtain ⟨R,hr,hR,hRD,hRG,hRt,hra,hm,he⟩ :=
    OperatorSupport.range_replacement_with_trace_bound M τ htr D G hD hG
  obtain ⟨E,hE,hRE,hED,hEt⟩ := exists_projection_between M τ hdiff hnormal R D hR hD hRD
    (τ G).re hRt htrace
  have hEG : τ E=τ G := hEt.trans (projection_trace_eq_real M τ G hG).symm
  obtain ⟨hprod,herr⟩ := he E hE hRE hED hEG
  exact ⟨E,hE,hED,hEG,hprod,herr⟩

end SynchronousBinary.VonNeumannProjection
