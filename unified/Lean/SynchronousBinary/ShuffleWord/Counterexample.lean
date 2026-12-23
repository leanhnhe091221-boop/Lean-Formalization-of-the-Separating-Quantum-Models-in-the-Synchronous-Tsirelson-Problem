import SynchronousBinary.ShuffleWord.Tracial
import SynchronousBinary.ShuffleWord.Pencil

/-! # A counterexample to the selfadjoint shuffle-word conjecture

The four main results are stated in `Solution`.
`ShuffleWord.Tracial` proves Theorem 3.3 and the general gap in Theorem 3.4.
`ShuffleWord.Pencil` provides an obstructed triple in a II₁ factor.
Here the same triple witnesses the gap and refutes the conjecture.
-/

noncomputable section
namespace SynchronousBinary.Six
open MatrixAnalysis
open scoped ComplexOrder

/-- Theorem 3.4, last assertion. A single triple in a II₁ factor satisfies
both the spectral obstruction and the maximum-error bound. -/
theorem exists_factor_pencil_with_bmv_gap :
    ∃ (M : FiniteModel) (a b c : M.algebra.toStarSubalgebra),
      VonNeumannFactor.IsFactor M.algebra ∧ VonNeumannProjection.Diffuse M.algebra ∧
      IsPencilWitness M a b c ∧ HasBMVGap M a b c := by
  obtain ⟨M, a, b, c, fac, dif, h⟩ := exists_obstructed_factor_pencil
  have witness : IsPencilWitness M a b c := h
  exact ⟨M, a, b, c, fac, dif, witness, witness.bmv_gap⟩

/-- A positive contractive triple in a II₁ factor with a uniform gap for
one finite nonempty family of BMV polynomials, over all matrix sizes. -/
theorem exists_shuffle_word_counterexample :
    ∃ (M : FiniteModel) (a b c : M.algebra.toStarSubalgebra),
      VonNeumannFactor.IsFactor M.algebra ∧ VonNeumannProjection.Diffuse M.algebra ∧
      0 ≤ a ∧ ‖a‖ ≤ 1 ∧ 0 ≤ b ∧ ‖b‖ ≤ 1 ∧ a*b = 0 ∧
      (spectrum ℝ a).Finite ∧ (spectrum ℝ b).Finite ∧ IsStarProjection c ∧
      Shuffle.Gap M.trace ![a,b,c] := by
  obtain ⟨M, a, b, c, factor, diffuse, witness, gap⟩ := exists_factor_pencil_with_bmv_gap
  obtain ⟨pa, na, pb, nb, ab, fa, fb, pc, _⟩ := witness
  exact ⟨M, a, b, c, factor, diffuse, pa, na, pb, nb, ab, fa, fb, pc, hasBMVGap_iff.mp gap⟩

/-- Three letters suffice, even with no norm bound on the approximating matrices. -/
theorem not_selfAdjointShuffleConjecture : ¬ SelfAdjointShuffleConjecture := by
  intro h
  obtain ⟨M, a, b, c, factor, diffuse, pa, na, pb, nb, _, _, _, pc, F, _, pos, ε, hε, gap⟩ :=
    exists_shuffle_word_counterexample
  have sa : ∀ i, IsSelfAdjoint (![a,b,c] i) := by
    intro i
    fin_cases i
    · exact pa.isSelfAdjoint
    · exact pb.isSelfAdjoint
    · exact pc.isSelfAdjoint
  have cap : ∀ i, ‖![a,b,c] i‖ ≤ 1 := by
    intro i
    fin_cases i
    · exact na
    · exact nb
    · exact IsStarProjection.norm_le _ pc
  obtain ⟨d, hd, Y, hY, close⟩ := h M factor diffuse ![a,b,c] sa cap F pos ε hε
  obtain ⟨α, hα, far⟩ := gap d hd Y hY
  exact (close α hα).not_ge far

end SynchronousBinary.Six
