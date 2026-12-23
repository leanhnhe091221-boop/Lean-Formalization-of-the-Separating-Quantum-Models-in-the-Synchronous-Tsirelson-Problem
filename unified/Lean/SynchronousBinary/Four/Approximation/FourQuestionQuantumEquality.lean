import SynchronousBinary.Shared.Correlations.QuantumClosureCommuting
import SynchronousBinary.Four.Approximation.FourQuestionTensorApproximation

/-! Corollary four: equality of actual synchronous quantum-approximate and commuting tables. -/
noncomputable section
namespace SynchronousBinary.QuantumCorrelations

theorem four_question_quantum_iff_commuting (p : Table (Fin 4))
    (hs : ∀ i a b, a≠b → p i i a b=0) :
    CommutingRealizable p ↔ p ∈ closure {q : Table (Fin 4) | FiniteTensorRealizable q} := by
  constructor
  · rintro ⟨H,hN,hI,hC,E,F,Ω,hΩ,hE,hF,hc,rfl⟩
    exact four_question_mem_quantum_closure E F Ω hΩ hE hF hc hs
  · intro hp
    exact quantum_closure_commuting_realizable hp hs

theorem four_question_synchronous_quantum_eq_commuting :
    {p : Table (Fin 4) | p ∈ closure {q : Table (Fin 4) | FiniteTensorRealizable q} ∧ SynchronousTable p}=
    {p : Table (Fin 4) | CommutingRealizable p ∧ SynchronousTable p} := by
  ext p
  constructor
  · rintro ⟨hp,hs⟩
    exact ⟨(four_question_quantum_iff_commuting p hs.synchronous).mpr hp,hs⟩
  · rintro ⟨hp,hs⟩
    exact ⟨(four_question_quantum_iff_commuting p hs.synchronous).mp hp,hs⟩

theorem four_question_quantum_closure_synchronous_approximation (p : Table (Fin 4))
    (hp : p ∈ closure {q : Table (Fin 4) | FiniteTensorRealizable q})
    (hs : ∀ i a b, a≠b → p i i a b=0) (ε : ℝ) (hε : 0<ε) :
    ∃ q : Table (Fin 4), FiniteTensorRealizable q ∧ SynchronousTable q ∧
      ∀ i j a b, |p i j a b-q i j a b|<ε := by
  have h := quantum_closure_commuting_realizable hp hs
  rcases h with ⟨H,hN,hI,hC,E,F,Ω,hΩ,hE,hF,hc,rfl⟩
  exact four_question_finiteTensor_approximation E F Ω hΩ hE hF hc hs ε hε

end SynchronousBinary.QuantumCorrelations
