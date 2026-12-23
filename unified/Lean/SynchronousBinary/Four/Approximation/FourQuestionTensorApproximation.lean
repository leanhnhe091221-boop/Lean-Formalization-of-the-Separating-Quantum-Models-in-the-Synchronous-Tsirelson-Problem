import SynchronousBinary.Matrix.Estimates.MatrixTensorRealization
import SynchronousBinary.Shared.Correlations.CommutingStrategyRealization

/-! Actual four-question synchronous commuting strategies are limits of exactly synchronous
finite-dimensional tensor strategies. The closure here is the actual quantum table closure. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open GrowthAnalysis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem four_question_finiteTensor_approximation (E F : Fin 4 → H →L[ℂ] H) (Ω : H) (hΩ : ‖Ω‖=1)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i))
    (hc : ∀ i j, Commute (E i) (F j))
    (hs : ∀ i a b, a≠b → CommutingStrategy.table E F Ω i i a b=0) (ε : ℝ) (hε : 0<ε) :
    ∃ q : Table (Fin 4), FiniteTensorRealizable q ∧ SynchronousTable q ∧
      ∀ i j a b, |CommutingStrategy.table E F Ω i j a b-q i j a b|<ε := by
  have h := CommutingStrategy.four_question_matrix_approximation E F Ω hΩ hE hF hc hs ε hε
  rcases h with ⟨m,hm,he⟩
  exact ⟨binaryTable m,matrixRealizable_finiteTensor m hm,matrixRealizable_synchronous m hm,he⟩

theorem four_question_mem_quantum_closure (E F : Fin 4 → H →L[ℂ] H) (Ω : H) (hΩ : ‖Ω‖=1)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i))
    (hc : ∀ i j, Commute (E i) (F j))
    (hs : ∀ i a b, a≠b → CommutingStrategy.table E F Ω i i a b=0) :
    CommutingStrategy.table E F Ω ∈ closure {p : Table (Fin 4) | FiniteTensorRealizable p} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h := four_question_finiteTensor_approximation E F Ω hΩ hE hF hc hs ε hε
  rcases h with ⟨q,hq,_,he⟩
  refine ⟨q,hq,(dist_pi_lt_iff hε).mpr fun i => (dist_pi_lt_iff hε).mpr fun j =>
    (dist_pi_lt_iff hε).mpr fun a => (dist_pi_lt_iff hε).mpr fun b => ?_⟩
  simpa only [Real.dist_eq] using he i j a b

end SynchronousBinary.QuantumCorrelations
