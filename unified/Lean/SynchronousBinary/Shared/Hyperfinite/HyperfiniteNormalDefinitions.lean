import SynchronousBinary.Shared.Traces.TracialNormalUltrapower
import SynchronousBinary.Shared.Hyperfinite.HyperfiniteProjectionRepresentatives

/-! Concrete hyperfinite ultrapower construction and matrix representatives. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace SynchronousBinary.Hyperfinite
open Filter
open SynchronousBinary.MatrixAnalysis
open scoped Topology ComplexOrder
open scoped MatrixOrder Matrix.Norms.L2Operator

abbrev UltrapowerHilbert := TracialUltrapower.TraceHilbert trace trace_cyclic trace_one (hyperfilter ℕ)

def ultrapowerAlgebra : VonNeumannAlgebra UltrapowerHilbert :=
  TracialUltrapower.vonNeumannAlgebra trace trace_cyclic trace_one (hyperfilter ℕ)

def ultrapowerNormalTrace : ultrapowerAlgebra.toStarSubalgebra →ₚ[ℂ] ℂ :=
  TracialUltrapower.finitePositiveTrace trace trace_cyclic trace_one (hyperfilter ℕ)

def ultrapowerEquiv : Ultrapower ≃⋆ₐ[ℂ] ultrapowerAlgebra.toStarSubalgebra :=
  TracialUltrapower.finiteEquiv trace trace_cyclic trace_one (hyperfilter ℕ) Nat.hyperfilter_le_atTop

theorem ultrapowerEquiv_trace (x : Ultrapower) :
    ultrapowerNormalTrace (ultrapowerEquiv x)=ultrapowerTrace x :=
  TracialUltrapower.finiteEquiv_trace trace trace_cyclic trace_one (hyperfilter ℕ) Nat.hyperfilter_le_atTop x

theorem ultrapowerNormalTrace_normal :
    VonNeumannProjection.NormalOnPositive ultrapowerAlgebra ultrapowerNormalTrace :=
  TracialUltrapower.finiteTrace_normal_positive trace trace_cyclic trace_one (hyperfilter ℕ)

end SynchronousBinary.Hyperfinite
