import SynchronousBinary.Tsirelson.ArithmeticMinpoly
import SynchronousBinary.Tsirelson.WordGenericPoint

/-! The pointwise consequences of Appendix A needed to obtain all
coordinate systems from a single generic inverse-chart point. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.GapChart

variable {κ : Type*} (T : GapChart κ) (z : GapVector)

def genericCoefficient (i : Fin 8) : ℝ :=
  limitingCoefficients z (T.M z) i - 2*T.M z i 7 - 2*T.R z i 7

structure GenericInput [Fintype κ] : Prop where
  algebraic : ∀ i, IsAlgebraic (relativeField z) (T.normalized z i)
  unused_equal : ∀ c : κ → ℝ, (∀ i, c i ∈ parameterField (invGaps z)) →
    (∑ i, c i * T.unused z i) ∈ parameterField (invGaps z) → ∀ i j, c i = c j
  unused_degree : ∀ {P Q : GapPolynomial}, Q ≠ 0 →
    evReal (invGaps z) P = evReal (invGaps z) Q *
      ((∑ j, T.unused z j) * ∏ k, (z k)⁻¹) → 2 ≤ Q.totalDegree
  coeff_ne : ∀ {i}, i ≠ 7 → T.genericCoefficient z i ≠ 0
  ratio_degree : ∀ {i j} {P Q : GapPolynomial}, i ≠ j → i ≠ 7 → j ≠ 7 → P ≠ 0 → Q ≠ 0 →
    evReal (invGaps z) P * T.genericCoefficient z j =
      evReal (invGaps z) Q * T.genericCoefficient z i → 2 ≤ Q.totalDegree

end SynchronousBinary.Tsirelson.Word.GapChart
