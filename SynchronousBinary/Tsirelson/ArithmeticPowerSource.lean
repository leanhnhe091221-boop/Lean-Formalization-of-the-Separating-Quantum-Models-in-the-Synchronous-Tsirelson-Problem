import SynchronousBinary.Tsirelson.ArithmeticHypotheses

/-! A common primitive family and coordinate identities before the
independence dichotomies and degree bounds are applied. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.GapChart
open Polynomial

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (T : GapChart κ) (z : GapVector)

structure PowerSource where
  degree : ℕ
  family : WeightedEquation degree
  primitive : SampleFunction ℂ
  equation : ∃ E : GapPolynomial, E ≠ 0 ∧ ∀ p H, T.sample E p H →
    aeval (primitive p H) ((family.F p).map (algebraMap ℤ ℚ)) = 0
  augmented : LinearIndependent (parameterField (invGaps z)) (Word.augmented (T.unused z)) →
    ∃ E : GapPolynomial, E ≠ 0 ∧
      T.Coordinates E degree primitive (fun p H => Word.augmented (T.unusedSample p H))
  omitted : ∀ (j : κ), LinearIndependent (parameterField (invGaps z)) (Word.omitted j (T.unused z)) →
    ∃ E : GapPolynomial, E ≠ 0 ∧
      T.Coordinates E degree primitive (fun p H => Word.omitted j (T.unusedSample p H))
  sum_fraction : ∀ F : GapFraction (Fin 8), evReal (invGaps z) F.denominator ≠ 0 →
    evReal (invGaps z) F.numerator = evReal (invGaps z) F.denominator *
      ((∑ j, T.unused z j) * ∏ k, (z k)⁻¹) →
    ∃ E : GapPolynomial, E ≠ 0 ∧ ∀ p H, T.sample E p H →
      (∑ i, T.unusedSample p H i) * (∏ i, p i) = F.value p
  pair : ∀ i j : Fin 8, LinearIndependent (parameterField (invGaps z))
        ![T.genericCoefficient z j / z 7, T.genericCoefficient z i / z 7] →
    ∃ E : GapPolynomial, E ≠ 0 ∧ T.Coordinates E degree primitive
      (fun p H => ![T.coefficientSample p H j / (selectedVector p H 7),
         T.coefficientSample p H i / (selectedVector p H 7)])
  pair_fraction : ∀ (i j : Fin 8) (F : GapFraction (Fin 8)),
    evReal (invGaps z) F.denominator ≠ 0 →
    evReal (invGaps z) F.numerator * T.genericCoefficient z j =
      evReal (invGaps z) F.denominator * T.genericCoefficient z i →
    ∃ E : GapPolynomial, E ≠ 0 ∧ ∀ p H, T.sample E p H →
      T.coefficientSample p H i / (selectedVector p H 7) =
        F.value p * (T.coefficientSample p H j / (selectedVector p H 7))

end SynchronousBinary.Tsirelson.Word.GapChart
