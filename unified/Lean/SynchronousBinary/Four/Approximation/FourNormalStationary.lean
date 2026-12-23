import SynchronousBinary.Shared.Traces.NormalTracialMomentModels
import SynchronousBinary.Four.Approximation.FourSeparation
import SynchronousBinary.Four.Approximation.FourObjectiveVariation
import SynchronousBinary.Shared.Traces.VonNeumannCStarOrder

/-! The stationary-counterexample reduction in the paper's actual finite
von Neumann moment set. This uses compact maximization and unitary variation,
independently of the four-projection approximation theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.FourGraded
open scoped ComplexOrder

theorem normal_stationary_counterexample
    (h : (normalTracialMomentSet (Fin 4) \ closure (finiteNormalTracialMomentSet (Fin 4))).Nonempty) :
    ∃ (m : Moments (Fin 4)) (r : NormalTracialRealization m) (a : Fin 6 → ℝ),
      m ∉ closure (finiteNormalTracialMomentSet (Fin 4)) ∧
      AlgebraicIndependent ℚ a ∧
      ∀ i, Commute (r.projections i) (∑ j, sixWeights a i j • r.projections j) := by
  obtain ⟨m₀, ⟨r₀⟩, hn₀⟩ := h
  have he₀ : m₀ = fun i j => (r₀.trace (r₀.projections i * r₀.projections j)).re :=
    funext fun i => funext (r₀.moments i)
  have hclosure : closure (finiteNormalTracialMomentSet (Fin 4)) =
      {m : Moments (Fin 4) | MatrixApproximable m} := by
    rw [finite_normal_tracial_moment_set_eq,
      QuantumCorrelations.finite_tracial_closure_eq_matrix_closure,
      ← matrixApproximable_set_eq_closure]
  have hnot : ¬MatrixApproximable m₀ := by simpa only [hclosure, Set.mem_ofPred_eq] using hn₀
  have hadm : Admissible m₀ := by
    rw [he₀]
    exact cstar_moments_admissible r₀.trace r₀.normalized r₀.cyclic r₀.projections r₀.isProjection
  obtain ⟨b, a, ha, hsep⟩ := exists_generic_matrix_separator m₀ hadm hnot
  obtain ⟨m, hm, hmax⟩ := (normal_tracial_moments_compact_convex (ι := Fin 4)).1.exists_isMaxOn
    ⟨m₀, ⟨r₀⟩⟩ (fourObjective_continuous b a).continuousOn
  obtain ⟨r⟩ := hm
  have hn : ¬MatrixApproximable m := by
    intro hfin
    exact (not_lt_of_ge (hmax ⟨r₀⟩)) (hsep m hfin)
  refine ⟨m, r, a, ?_, ha, ?_⟩
  · simpa only [hclosure, Set.mem_ofPred_eq] using hn
  · have he : m = fun i j => (r.trace (r.projections i * r.projections j)).re :=
      funext fun i => funext (r.moments i)
    have hmax' : ∀ Q : Fin 4 → r.algebra.toStarSubalgebra,
        (∀ j, IsStarProjection (Q j)) →
        fourObjective b a (fun j k => (r.trace (Q j * Q k)).re) ≤
          fourObjective b a (fun j k => (r.trace (r.projections j * r.projections k)).re) := by
      intro Q hQ
      rw [← he]
      apply hmax
      rw [normal_tracial_moment_set_eq]
      exact TracialWords.cstar_moments_mem r.trace r.normalized r.cyclic Q hQ
    have hlocal := objective_maximum_local (realTrace r.trace)
      (fun x y => congrArg Complex.re (r.cyclic x y)) r.projections r.isProjection b a hmax'
    intro i
    apply FourStationarity.commute_of_unitary_maximum (realTrace r.trace)
      (fun x y => congrArg Complex.re (r.cyclic x y))
      (realTrace_faithful r.trace r.faithful) (r.projections i)
      (∑ j, sixWeights a i j • r.projections j) (r.isProjection i).isSelfAdjoint _ (hlocal i)
    exact isSelfAdjoint_sum _ fun j _ => (IsSelfAdjoint.all _).smul (r.isProjection j).isSelfAdjoint

end SynchronousBinary.FourGraded
