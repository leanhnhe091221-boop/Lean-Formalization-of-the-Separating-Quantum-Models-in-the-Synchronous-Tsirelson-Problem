import SynchronousBinary.Tsirelson.ArithmeticLift

/-! Explicit polynomial lifts of the unused gaps and the coefficients
at a normalized sample point. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.GapChart
open MvPolynomial

theorem lift_unused {κ : Type*} {T : GapChart κ} {z : GapVector} (hz : z ∈ T.U)
    (j : κ) : T.Lifts z (T.unused z j) (fun p H => T.unusedSample p H j) := by
  refine ⟨X 7,X (.inr (.inl j)),?_,?_,?_⟩
  · simpa [evReal,invGaps] using (T.positive z hz 7).ne'
  · simp [evReal,invGaps,normalized,div_eq_mul_inv]
  intro p H _
  simp [jointEval,normalized,unusedSample,evalAt]
  change T.unused (selectedVector p H) j / (H / (p 7 : ℝ)) = _
  simp only [div_div_eq_mul_div,mul_div_right_comm]

set_option linter.unusedVariables false in
theorem lift_coeff {κ : Type*} {T : GapChart κ} {z : GapVector} (hz : z ∈ T.U)
    (i : Fin 8) :
    T.Lifts z (T.genericCoefficient z i / z 7)
      (fun p H => T.coefficientSample p H i / selectedVector p H 7) := by
  refine ⟨1,X (.inl i) * X (.inr (.inr (.inl (i,i)))) +
    X (.inl 7) * X (.inr (.inr (.inl (7,7)))) -
    2 * X (.inr (.inr (.inl (i,7)))) - 2 * X (.inr (.inr (.inr (i,7)))),?_,?_,?_⟩
  · simp
  · simp [normalized,genericCoefficient,limitingCoefficients,invGaps,div_eq_mul_inv]
    ring
  intro p H _
  simp [jointEval,normalized,coefficientSample,squareCoefficients,div_eq_mul_inv]
  ring

end SynchronousBinary.Tsirelson.Word.GapChart
