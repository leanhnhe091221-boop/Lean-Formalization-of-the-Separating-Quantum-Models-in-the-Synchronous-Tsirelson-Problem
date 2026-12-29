import SynchronousBinary.Tsirelson.Moments
import SynchronousBinary.Tsirelson.BalancedElliptope
import SynchronousBinary.Tsirelson.UnbalancedLimitSelection
import Mathlib.Analysis.Convex.KreinMilman

/-! §3. A compact generating set for D(4). Krein–Milman alone only
gives a closed convex hull. The rank identity controls the extra
limit points, so the final hull needs no closure. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open QuantumCorrelations

def unbalancedLocus : Set (Moments (Fin 4)) :=
  {M | ∃ d : ℕ, 0 < d ∧ M ∈ fixedSizeMoments (Fin 4) d ∧
    ∑ i, (M i i - 1/2)^2 = 1/(d : ℝ)^2}

def balancedLocus : Set (Moments (Fin 4)) :=
  {M | ∀ i, M i i = 1/2}

theorem balanced_closed : IsClosed balancedLocus := by
  simp only [balancedLocus, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const

theorem unbalanced_closed_away_from_center {M : Moments (Fin 4)}
    (h : M ∉ balancedLocus) (hc : M ∈ closure unbalancedLocus) : M ∈ unbalancedLocus :=
  unbalanced_limit_realization (not_forall.mp h) hc

theorem matrix_in_finite {n : ℕ} {M : Moments (Fin n)} (h : MatrixRealizable M) :
    M ∈ Dfin n := by
  rw [Dfin,finite_normal_tracial_moment_set_eq]
  exact matrixRealizable_finiteTracial h

theorem extreme_limits_matrix
    (rank : ∀ M ∈ (D 4).extremePoints ℝ, (∃ i, M i i ≠ 1/2) → M ∈ unbalancedLocus)
    {M : Moments (Fin 4)} (hM : M ∈ closure ((D 4).extremePoints ℝ)) :
    MatrixRealizable M := by
  have hc : IsCompact (D 4) := (proposition_2_1 (ι := Fin 4)).2.2.2.2.2.2.2.2.2.1
  have hd := closure_minimal extremePoints_subset hc.isClosed hM
  by_cases hb : M ∈ balancedLocus
  · exact ⟨4,by decide,balanced_size_four hd hb⟩
  have hs : (D 4).extremePoints ℝ ⊆ balancedLocus ∪ unbalancedLocus := by
    intro m hm
    by_cases h : m ∈ balancedLocus
    · exact Or.inl h
    · exact Or.inr (rank m hm (not_forall.mp h))
  have hh := closure_mono hs hM
  rw [closure_union,balanced_closed.closure_eq] at hh
  obtain ⟨d,hd',hp,_⟩ := unbalanced_closed_away_from_center hb (hh.resolve_left hb)
  exact ⟨d,hd',hp⟩

theorem exact_four_of_extreme_radii
    (rank : ∀ M ∈ (D 4).extremePoints ℝ, (∃ i, M i i ≠ 1/2) → M ∈ unbalancedLocus) :
    Exact 4 := by
  obtain ⟨hf,hd,hc,_⟩ := (proposition_2_1 (ι := Fin 4)).2.2.2.2.2.2.2
  let K := closure ((D 4).extremePoints ℝ)
  have hk : IsCompact K :=
    hc.of_isClosed_subset isClosed_closure (closure_minimal extremePoints_subset hc.isClosed)
  have hsub : K ⊆ Dfin 4 :=
    fun _ h => matrix_in_finite (extreme_limits_matrix rank h)
  have hh : D 4 ⊆ convexHull ℝ K := by
    conv_lhs => unfold D; rw [← closure_convexHull_extremePoints hc hd]
    exact closure_minimal (convexHull_mono subset_closure)
      (compact_convexHull_of_finiteDimensional hk).isClosed
  exact hh.trans (convexHull_min hsub hf)

end SynchronousBinary.Tsirelson
