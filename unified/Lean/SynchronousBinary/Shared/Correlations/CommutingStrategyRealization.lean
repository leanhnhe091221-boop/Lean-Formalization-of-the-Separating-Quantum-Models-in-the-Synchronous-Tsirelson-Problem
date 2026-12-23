import SynchronousBinary.Shared.Correlations.CommutingStrategyTable
import SynchronousBinary.Shared.Traces.FiniteVonNeumannWordRealization
import SynchronousBinary.Four.Approximation.FourProjectionApproximation
import SynchronousBinary.Shared.Correlations.Approximation

/-! Actual synchronous commuting strategies have finite von Neumann trace realizations;
four-question strategy tables consequently admit normalized matrix approximation. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.CommutingStrategy
open FourWordSpan TracialWords
open scoped ComplexOrder
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem exists_finite_tracial_realization (E F : ι → H →L[ℂ] H) (Ω : H) (hΩ : ‖Ω‖=1)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i))
    (hc : ∀ i j, Commute (E i) (F j))
    (hs : ∀ i a b, a≠b → table E F Ω i i a b=0) :
    ∃ r : FiniteVonNeumannRealization (fun w : List ι => inner ℂ Ω ((w.map E).prod Ω)),
      ∀ i j a b, (r.trace (outcome (r.projections i) a*outcome (r.projections j) b)).re=
        table E F Ω i j a b := by
  have hf := isTracialWordState_of_synchronous E F Ω hΩ hE hF hc hs
  have hr := exists_finite_realization _ hf
  rcases hr with ⟨r⟩
  refine ⟨r,?_⟩
  have hp (i j : ι) : r.trace (r.projections i*r.projections j)=vectorState Ω (E i*E j) := by
    simpa [wordValue] using r.moments [i,j]
  have hm : (fun i j => (r.trace (r.projections i*r.projections j)).re)=
      (fun i j => (vectorState Ω (E i*E j)).re) := by
    funext i j
    exact congrArg Complex.re (hp i j)
  intro i j a b
  calc
    _=binaryTable (fun i j => (r.trace (r.projections i*r.projections j)).re) i j a b :=
      projection_table_identity r.trace.toLinearMap r.normalized r.projections
        (fun i => (r.isProjection i).isIdempotentElem.eq) i j a b
    _=table E F Ω i j a b := by
      rw [table_eq_binaryTable E F Ω hΩ hE (synchronous_vectors E F Ω hE hF hs)]
      exact congrArg (fun m => binaryTable m i j a b) hm

theorem four_question_matrix_approximation (E F : Fin 4 → H →L[ℂ] H) (Ω : H) (hΩ : ‖Ω‖=1)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i))
    (hc : ∀ i j, Commute (E i) (F j))
    (hs : ∀ i a b, a≠b → table E F Ω i i a b=0) (ε : ℝ) (hε : 0<ε) :
    ∃ m : Moments (Fin 4), MatrixRealizable m ∧
      ∀ i j a b, |table E F Ω i j a b-binaryTable m i j a b|<ε := by
  have hf := isTracialWordState_of_synchronous E F Ω hΩ hE hF hc hs
  let r := faithfulRealization _ hf
  have hm := four_projection_matrixApproximable r.trace r.normalized r.cyclic r.projections r.isProjection
  have he : (fun i j => (r.trace (r.projections i*r.projections j)).re)=
      (fun i j => (vectorState Ω (E i*E j)).re) := by
    funext i j
    exact congrArg Complex.re (by simpa [wordValue] using r.moments [i,j])
  rw [he] at hm
  have ha := (binaryTable_approximation_iff _).mp hm ε hε
  rcases ha with ⟨m,hm,ha⟩
  refine ⟨m,hm,?_⟩
  rw [table_eq_binaryTable E F Ω hΩ hE (synchronous_vectors E F Ω hE hF hs)]
  exact ha

end SynchronousBinary.CommutingStrategy
