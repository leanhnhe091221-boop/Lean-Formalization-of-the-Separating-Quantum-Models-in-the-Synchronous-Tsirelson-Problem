import SynchronousBinary.Tsirelson.ThresholdSelection
import SynchronousBinary.Tsirelson.ThresholdGeneric
import SynchronousBinary.Tsirelson.ArithmeticGeneric

/-! The physical input for the five-question implication and Proposition 9.2.
All specialized lines are taken on genuine connected inverse charts. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Threshold.Physical
open Filter

theorem chart_arithmetic : ∀ᶠ n in atTop, ChartArithmetic n :=
  charts_of_generic Word.GapChart.of_generic

/-- Simultaneous pure-power selection, signs and arithmetic on a whole
neighborhood of the equal-weight field in every sufficiently large odd dimension. -/
theorem proposition_9_2 : ∀ᶠ n in atTop, DenseSelection n :=
  dense_of_chart chart_arithmetic

/-- Unconditional physical input to Proposition 11.2. -/
theorem physical_input_five : PhysicalInputFive :=
  physicalInput_of_chart chart_arithmetic

end SynchronousBinary.Tsirelson.Threshold.Physical
