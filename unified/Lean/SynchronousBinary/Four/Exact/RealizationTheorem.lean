import SynchronousBinary.Four.Exact.RankProfiles
import SynchronousBinary.Four.Exact.Determinant
import SynchronousBinary.Four.Exact.EqualWeights
import SynchronousBinary.Four.Exact.MatrixStability
import SynchronousBinary.Four.Exact.AnswerFlip
import SynchronousBinary.Four.Exact.Realization
import SynchronousBinary.Four.Approximation.FourQuestionQuantumEquality
import SynchronousBinary.Shared.Traces.NormalCommutingMomentCorrespondence

/-!
# Theorem 4.1. Exact realization for four binary questions

This is the Section 4 proof used by Solution. The three correlation
sets below use the existing physical models. In particular the middle
set takes the closure of *all* finite tensor correlations before imposing
synchrony. The last set has no closure.
-/
noncomputable section
namespace SynchronousBinary.QuantumCorrelations

/-- Direct equality of the synchronous commuting and finite tensor models. -/
theorem four_question_synchronous_commuting_eq_finite :
    {p : Table (Fin 4) | CommutingRealizable p ∧ SynchronousTable p} =
    {p : Table (Fin 4) | FiniteTensorRealizable p ∧ SynchronousTable p} := by
  rw [commuting_synchronous_eq_normal_image, finite_synchronous_eq_tracial_image,
    ← four_normal_tracial_moment_eq, finite_normal_tracial_moment_set_eq]

/-- Theorem 4.1 in the same table notation as the four-question approximation theorem.
The two equalities are ordered as Cqcˢ = Cqaˢ and Cqaˢ = Cqˢ. -/
theorem four_question_synchronous_quantum_exact :
    ({p : Table (Fin 4) | CommutingRealizable p ∧ SynchronousTable p} =
     {p : Table (Fin 4) | p ∈ closure {q : Table (Fin 4) | FiniteTensorRealizable q} ∧
       SynchronousTable p}) ∧
    ({p : Table (Fin 4) | p ∈ closure {q : Table (Fin 4) | FiniteTensorRealizable q} ∧
       SynchronousTable p} =
     {p : Table (Fin 4) | FiniteTensorRealizable p ∧ SynchronousTable p}) :=
  ⟨four_question_synchronous_quantum_eq_commuting.symm,
    four_question_synchronous_quantum_eq_commuting.trans
      four_question_synchronous_commuting_eq_finite⟩

/-- Only the zero probabilities for unequal outputs at equal inputs are needed. -/
theorem four_question_commuting_iff_finite (p : Table (Fin 4))
    (hs : ∀ i a b, a ≠ b → p i i a b = 0) :
    CommutingRealizable p ↔ FiniteTensorRealizable p := by
  constructor
  · intro hp
    have h := (physical_synchrony_iff p (Or.inr (Or.inr hp))).mpr hs
    exact ((Set.ext_iff.mp four_question_synchronous_commuting_eq_finite p).mp ⟨hp,h⟩).1
  · intro hp
    have h := (physical_synchrony_iff p (Or.inl hp)).mpr hs
    exact ((Set.ext_iff.mp four_question_synchronous_commuting_eq_finite p).mpr ⟨hp,h⟩).1

theorem four_question_quantum_closure_iff_finite (p : Table (Fin 4))
    (hs : ∀ i a b, a ≠ b → p i i a b = 0) :
    p ∈ closure {q : Table (Fin 4) | FiniteTensorRealizable q} ↔ FiniteTensorRealizable p :=
  (four_question_quantum_iff_commuting p hs).symm.trans (four_question_commuting_iff_finite p hs)

/-- The complete Theorem 4.1 with the synchrony equations written out,
using the same models as the three moment bijections in Proposition 2.5. -/
theorem four_exact_main :
    finiteNormalTracialMomentSet (Fin 4) = normalTracialMomentSet (Fin 4) ∧
    ({p : Table (Fin 4) | CommutingRealizable p ∧ ∀ i a b, a ≠ b → p i i a b = 0} =
     {p : Table (Fin 4) | p ∈ closure {q : Table (Fin 4) | FiniteTensorRealizable q} ∧
       ∀ i a b, a ≠ b → p i i a b = 0}) ∧
    ({p : Table (Fin 4) | p ∈ closure {q : Table (Fin 4) | FiniteTensorRealizable q} ∧
       ∀ i a b, a ≠ b → p i i a b = 0} =
     {p : Table (Fin 4) | FiniteTensorRealizable p ∧ ∀ i a b, a ≠ b → p i i a b = 0}) := by
  refine ⟨four_normal_tracial_moment_eq, ?_, ?_⟩
  · ext p
    exact and_congr_left (four_question_quantum_iff_commuting p)
  · ext p
    exact and_congr_left (four_question_quantum_closure_iff_finite p)

end SynchronousBinary.QuantumCorrelations
