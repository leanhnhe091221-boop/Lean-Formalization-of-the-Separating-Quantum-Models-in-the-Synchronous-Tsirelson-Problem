import SynchronousBinary.Shared.Traces.DiffuseTraceDefinitions

/-! The concrete positive functional defined by a vector in the represented Hilbert space. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.VonNeumannProjection
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def vectorTrace (M : VonNeumannAlgebra H) (Ω : H) : M.toStarSubalgebra →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    (((innerSL ℂ Ω).comp (ContinuousLinearMap.apply ℂ H Ω)).toLinearMap.comp
      M.toStarSubalgebra.subtype.toLinearMap)
    (by
      intro T hT
      exact (ContinuousLinearMap.nonneg_iff_isPositive (T : H →L[ℂ] H)).mp hT |>.inner_nonneg_right Ω)

end SynchronousBinary.VonNeumannProjection
