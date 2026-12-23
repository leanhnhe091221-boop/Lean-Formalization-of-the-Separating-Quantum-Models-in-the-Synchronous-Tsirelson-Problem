import SynchronousBinary.Four.Exact.Candidates
import SynchronousBinary.Four.Exact.CompactHull
import SynchronousBinary.Four.Exact.ExtremeHull
import SynchronousBinary.Four.Approximation.FourSeparation

/-!
# Approximation of extreme points by irreducible stationary maxima

Separate the extreme point from the compact convex hull of the complement
of a neighborhood. A normalized matrix approximation still lies strictly
on its side of the separating hyperplane. Perturb the six edge weights,
then choose an irreducible maximizer in the neighborhood.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open FourGraded Set

lemma generic_maximum_outside {m : Moment} (hm : MatrixApproximable m)
    {K : Set Moment} (hk : IsCompact K) (hsub : K ⊆ {x : Moment | MatrixApproximable x})
    (hnot : m ∉ convexHull ℝ K) :
    ∃ y ∈ genericMaxima, y ∉ K := by
  obtain ⟨f,r,hl,hr⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ K) (compact_convexHull hk).isClosed hnot
  obtain ⟨m₀,hr₀,hm₀⟩ := mem_closure_iff.mp ((matrixApproximable_iff_mem_closure _).mp hm)
    {x | r < f x} (isOpen_lt continuous_const f.continuous) hr
  change r < f m₀ at hr₀
  obtain ⟨b,c,hf⟩ := linear_functional_fourObjective f
  have h₀ := matrixRealizable_admissible m₀ hm₀
  have hsep : ∀ z ∈ K, fourObjective b c z + (f m₀ - r) ≤ fourObjective b c m₀ := by
    intro z hz
    rw [← hf z (matrixApproximable_admissible _ (hsub hz)).1, ← hf m₀ h₀.1]
    have h := hl z (subset_convexHull ℝ K hz)
    linarith
  obtain ⟨a,ha,hsep'⟩ := exists_generic_strict_separator b c K m₀
    (admissible_edge_bound _ h₀)
    (fun z hz => admissible_edge_bound _ (matrixApproximable_admissible z (hsub hz)))
    _ (sub_pos.mpr hr₀) hsep
  obtain ⟨y,hy,hle⟩ := generic_maximum_dominates b ha hm₀
  exact ⟨y,hy,fun h => (hsep' y h).not_ge hle⟩

/-- In particular every open ball about an extreme point contains a
normalized matrix moment of an irreducible, generically stationary tuple. -/
theorem extreme_mem_closure_maxima {m : Moment}
    (hm : m ∈ extremePoints ℝ {x : Moment | MatrixApproximable x}) :
    m ∈ closure genericMaxima := by
  rw [mem_closure_iff]
  intro B hB hmb
  let K := {x : Moment | MatrixApproximable x} \ B
  have hk : IsCompact K := matrixApproximable_isCompact.diff hB
  have hsub : K ⊆ {x : Moment | MatrixApproximable x} := sdiff_subset
  have hnot : m ∉ convexHull ℝ K := by
    intro h
    have he := inter_extremePoints_subset_extremePoints_of_subset
      (convexHull_min hsub matrixApproximable_convex) ⟨h,hm⟩
    exact (extremePoints_convexHull_subset he).2 hmb
  obtain ⟨y,hy,hout⟩ := generic_maximum_outside hm.1 hk hsub hnot
  exact ⟨y,by_contra fun hn => hout ⟨(genericMaxima_subset hy).1,hn⟩,hy⟩

theorem extreme_candidate {m : Moment}
    (hm : m ∈ extremePoints ℝ {x : Moment | MatrixApproximable x}) : m ∈ candidates :=
  closure_minimal genericMaxima_subset candidates_closed (extreme_mem_closure_maxima hm)

theorem extreme_noncentral {m : Moment}
    (hm : m ∈ extremePoints ℝ {x : Moment | MatrixApproximable x})
    (hn : ∃ i, m i i ≠ 1 / 2) :
    ∃ d : ℕ, 0 < d ∧ RealizedAt d m ∧ (d : ℝ) = (Real.sqrt (deviation m))⁻¹ := by
  rcases (extreme_candidate hm).2 with h | ⟨d,hd,hr,he⟩
  · obtain ⟨i,hi⟩ := hn
    exact (hi ((deviation_eq_zero m).mp h i)).elim
  exact ⟨d,hd,hr,dimension_formula he⟩

/-- A further description of the full body by finite mixtures. -/
theorem approximation_eq_candidate_hull :
    {m : Moment | MatrixApproximable m} = convexHull ℝ candidates := by
  refine Subset.antisymm ?_ (convexHull_min (fun _ h => h.1) matrixApproximable_convex)
  rw [← convexHull_extremePoints_of_compact (s := {m : Moment | MatrixApproximable m})
    matrixApproximable_isCompact matrixApproximable_convex]
  exact convexHull_mono (fun _ hm => extreme_candidate hm)

end SynchronousBinary.FourExact
