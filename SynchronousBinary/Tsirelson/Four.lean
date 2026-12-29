import SynchronousBinary.Tsirelson.Endpoints
import SynchronousBinary.Tsirelson.UnbalancedClassification
import SynchronousBinary.Tsirelson.BalancedRank
import SynchronousBinary.Tsirelson.BalancedCurve
import SynchronousBinary.Tsirelson.UnbalancedFaceSum

/-! The finite-dimensional side of the threshold. -/
noncomputable section
namespace SynchronousBinary.Tsirelson

theorem exact_four : Exact 4 :=
  exact_four_of_extreme_radii (fun _ hm h => unbalanced_extreme_realization hm h)

theorem extreme_has_matrix {M : Moments (Fin 4)} (hm : M ∈ (D 4).extremePoints ℝ) :
    MatrixRealizable M :=
  extreme_limits_matrix (fun _ hn h => unbalanced_extreme_realization hn h) (subset_closure hm)

theorem equality_le_four {n : ℕ} (hn : 1 ≤ n) (h4 : n ≤ 4) :
    Cq n = Cqa n ∧ Cqa n = Cqc n :=
  equality_of_exact (exact_down hn h4 exact_four)

theorem closed_iff_le_four (n : ℕ) (hn : 1 ≤ n) :
    Cq n = Cqa n ↔ n ≤ 4 := by
  constructor
  · intro he
    by_contra h
    exact (Set.ssubset_iff_subset_ne.mp (nonclosure_ge_five (n := n) (by omega))).2 he
  · exact fun h => (equality_le_four hn h).1

theorem dichotomy_iff_not_E_five : Dichotomy ↔ ¬ E 5 :=
  dichotomy_iff.trans (and_iff_right exact_four)

theorem dichotomy_of_cycle_reduction (h : CycleReduction) : Dichotomy :=
  dichotomy_iff_not_E_five.mpr (no_five_of_reduction h)

end SynchronousBinary.Tsirelson
