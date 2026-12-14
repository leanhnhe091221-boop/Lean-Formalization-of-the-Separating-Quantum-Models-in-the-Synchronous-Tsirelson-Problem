import ShuffleWord.Tracial
import ShuffleWord.Pencil

/-! # A counterexample to the selfadjoint shuffle-word conjecture

Import `ShuffleWord` for the complete results of §3.2.
`ShuffleWord.Tracial` proves Theorem 3.3 and the general gap in Theorem 3.4.
`ShuffleWord.Pencil` provides an obstructed triple in a II₁ factor.
Here the same triple witnesses the gap and refutes the conjecture.
-/

noncomputable section
namespace SynchronousBinary.Six
open MatrixAnalysis
open scoped ComplexOrder

/-- The three-variable selfadjoint matrix formulation of the
shuffle-word-embedding conjecture. The matrices need not be contractions. -/
def SelfAdjointShuffleConjecture : Prop :=
  ∀ (M : FiniteModel), VonNeumannFactor.IsFactor M.algebra →
    VonNeumannProjection.Diffuse M.algebra →
    ∀ X : Fin 3 → M.algebra.toStarSubalgebra, (∀ i, IsSelfAdjoint (X i)) → (∀ i, ‖X i‖ ≤ 1) →
      ∀ F : Finset Shuffle.Index, (∀ α ∈ F, 0 < α.card) → ∀ ε : ℝ, 0 < ε →
        ∃ d : ℕ, 0 < d ∧ ∃ Y : Fin 3 → CMatrix d, (∀ i, IsSelfAdjoint (Y i)) ∧
          ∀ α ∈ F, ‖M.trace (Shuffle.bmv X α) - normalizedTrace (Shuffle.bmv Y α)‖ < ε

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
