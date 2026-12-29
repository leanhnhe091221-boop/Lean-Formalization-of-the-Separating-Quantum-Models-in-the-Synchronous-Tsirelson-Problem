import SynchronousBinary.Tsirelson.ArithmeticPowerSource

/-! Rational operations on normalized values with a denominator involving
only the reciprocal-gap parameters. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.GapChart

variable {κ : Type*} (T : GapChart κ) (z : GapVector)

def IsGeneric : Prop :=
  ∀ P : MvPolynomial (Fin 8 ⊕ FunctionIndex κ) ℚ,
    MvPolynomial.aeval (Sum.elim (invGaps z) (T.normalized z)) P = 0 →
      ∀ y ∈ T.U, ∀ H : ℝ,
        MvPolynomial.aeval (Sum.elim (fun i => H / y i) (T.normalized y)) P = 0

def jointEval (p : LengthVector) (H : ℝ) :=
  MvPolynomial.aeval (R := ℚ)
    (Sum.elim (fun i => (p i : ℝ)) (T.normalized (selectedVector p H)))

def Lifts (x : ℝ) (f : SampleFunction ℝ) : Prop :=
  ∃ (Q : GapPolynomial) (P : MvPolynomial (Fin 8 ⊕ FunctionIndex κ) ℚ),
    evReal (invGaps z) Q ≠ 0 ∧
    MvPolynomial.aeval (Sum.elim (invGaps z) (T.normalized z)) P = x * evReal (invGaps z) Q ∧
    ∀ p H, T.sample Q p H → T.jointEval p H P = f p H * (evalAt p Q : ℝ)

end SynchronousBinary.Tsirelson.Word.GapChart
