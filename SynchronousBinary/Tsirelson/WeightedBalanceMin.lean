import SynchronousBinary.Tsirelson.WeightedBalanceDeriv

/-! The log-volume energy and its properness penalty in finite dimension. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Balance
variable {I H : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H]

def energy (w : I → ℝ) (V : I → Submodule ℂ H) (g : H ≃ₗ[ℂ] H) : ℝ :=
  (∑ i, w i * Real.log (g.toLinearMap.comp (V i).subtype).normDet) -
    Real.log g.toLinearMap.normDet

def radius (g : H ≃ₗ[ℂ] H) : ℝ :=
  Real.log (max 1 (max ‖g.toLinearMap.toContinuousLinearMap‖
    ‖g.symm.toLinearMap.toContinuousLinearMap‖))

end SynchronousBinary.Tsirelson.Weighted.Balance
