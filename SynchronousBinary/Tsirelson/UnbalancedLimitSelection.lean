import SynchronousBinary.Tsirelson.UnbalancedLimit
import SynchronousBinary.FourSeparation
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Selection by strict local separation in Section 3.4. The six weights
can be perturbed in any prescribed dense set depending on the size of the
first approximant. This dependence matters in Proposition 3.3. -/
noncomputable section
open Set Filter Topology

namespace SynchronousBinary.Tsirelson

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem convexHull_of_range {n : ℕ} (v : Fin n → E) :
    convexHull ℝ (range v) =
      (fun w : Fin n → ℝ => ∑ i, w i • v i) '' stdSimplex ℝ (Fin n) := by
  let A : (Fin n → ℝ) →ₗ[ℝ] E := ∑ i, (LinearMap.proj i).smulRight (v i)
  have hA (w : Fin n → ℝ) : A w = ∑ i, w i • v i := by
    simp [A, LinearMap.sum_apply]
  have he : (A ∘ (fun i j : Fin n => if i = j then (1 : ℝ) else 0)) = v := by
    funext i
    simp [hA, ite_smul]
  simp_rw [← hA]
  rw [← convexHull_basis_eq_stdSimplex, LinearMap.image_convexHull, ← Set.range_comp, he]

/-- In finite dimensions, compact sets have compact convex hulls.
Carathéodory bounds the number of points in each convex combination. -/
theorem compact_convexHull_of_finiteDimensional {S : Set E} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  classical
  let K (n : ℕ) : Set E :=
    (fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i) ''
      (stdSimplex ℝ (Fin n) ×ˢ {v | ∀ i, v i ∈ S})
  have hk (n : ℕ) : IsCompact (K n) := by
    apply ((isCompact_stdSimplex ℝ (Fin n)).prod
      (isCompact_pi_infinite (fun _ : Fin n => hS))).image
    fun_prop
  have he : convexHull ℝ S = ⋃ n : Fin (Module.finrank ℝ E + 2), K n.val := by
    ext x
    constructor
    · intro hx
      rw [convexHull_eq_union] at hx
      obtain ⟨t, ht⟩ := mem_iUnion.mp hx
      obtain ⟨htS, ht⟩ := mem_iUnion.mp ht
      obtain ⟨ha, hx⟩ := mem_iUnion.mp ht
      have hn : Fintype.card t ≤ Module.finrank ℝ E + 1 :=
        ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e := (Fintype.equivFin t).symm
      let v := (Subtype.val : t → E) ∘ e
      have hv : range v = (t : Set E) := by
        unfold v
        rw [e.surjective.range_comp, Subtype.range_coe]
      rw [← hv, convexHull_of_range] at hx
      obtain ⟨w, hw, hx⟩ := hx
      refine mem_iUnion.mpr ⟨⟨Fintype.card t, Nat.lt_succ_of_le hn⟩, ?_⟩
      exact ⟨(w, v), ⟨hw, fun i => htS (e i).property⟩, hx⟩
    · intro hx
      obtain ⟨n, ⟨w, v⟩, ⟨hw, hv⟩, rfl⟩ := mem_iUnion.mp hx
      refine (convex_convexHull ℝ S).sum_mem (fun i _ => hw.1 i) hw.2 ?_
      exact fun i _ => subset_convexHull ℝ S (hv i)
  rw [he]
  exact isCompact_iUnion fun _ => hk _

/-- Every open neighborhood of an extreme point contains a strict slice. -/
theorem extreme_neighborhood_slice {S U : Set E} (hS : IsCompact S) (hc : Convex ℝ S)
    (hU : IsOpen U) {x : E} (hx : x ∈ S.extremePoints ℝ) (hxu : x ∈ U) :
    ∃ (f : E →L[ℝ] ℝ) (r : ℝ), (∀ y ∈ S \ U, f y < r) ∧ r < f x := by
  have hsub : S \ U ⊆ S \ {x} := sdiff_subset_sdiff_right (singleton_subset_iff.mpr hxu)
  have hn : x ∉ convexHull ℝ (S \ U) := fun h =>
    (hc.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hx).2 (convexHull_mono hsub h)
  obtain ⟨f, r, hy, hr⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (compact_convexHull_of_finiteDimensional (hS.diff hU)).isClosed hn
  exact ⟨f, r, fun y h => hy y (subset_convexHull ℝ _ h), hr⟩

end Geometry

open FourGraded

/-- Separation at four, retaining freedom to choose the six off-diagonal
coefficients in a dense set indexed by the first realizing dimension.
Any model scoring at least as well as the selected one belongs to U. -/
theorem extreme_local_four_objective
    (Ω : ℕ → Set (Fin 6 → ℝ)) (hdense : ∀ d, 0 < d → Dense (Ω d))
    {U : Set (Moments (Fin 4))} (hU : IsOpen U)
    {M : Moments (Fin 4)}
    (hM : M ∈ {N : Moments (Fin 4) | MatrixApproximable N}.extremePoints ℝ)
    (hMU : M ∈ U) :
    ∃ (d : ℕ) (b : Fin 4 → ℝ) (a : Fin 6 → ℝ) (N : Moments (Fin 4)),
      0 < d ∧ a ∈ Ω d ∧ N ∈ fixedSizeMoments (Fin 4) d ∧
      ∀ L : Moments (Fin 4), MatrixApproximable L → L ∉ U →
        fourObjective b a L < fourObjective b a N := by
  obtain ⟨f, r, hf, hr⟩ := extreme_neighborhood_slice
    matrixApproximable_isCompact matrixApproximable_convex hU hM hMU
  have happ : MatrixApproximable M := extremePoints_subset hM
  obtain ⟨N, hN, hreal⟩ := mem_closure_iff.mp ((matrixApproximable_iff_mem_closure M).mp happ)
    {L | r < f L} (isOpen_lt continuous_const f.continuous) hr
  change r < f N at hN
  have hn := matrixRealizable_admissible N hreal
  obtain ⟨d, hd, hp⟩ := hreal
  obtain ⟨b, c, hbc⟩ := linear_functional_fourObjective f
  let V : Set (Fin 6 → ℝ) := {a | ∑ e, |a e - c e| < (f N - r) / 3}
  have ho : IsOpen V := by
    apply isOpen_lt _ continuous_const
    fun_prop
  have hv : c ∈ V := by simp [V]; linarith
  obtain ⟨a, ha, hΩ⟩ := (hdense d hd).inter_open_nonempty V ho ⟨c, hv⟩
  change ∑ e, |a e - c e| < (f N - r) / 3 at ha
  refine ⟨d, b, a, N, hd, hΩ, hp, ?_⟩
  intro L hL hLu
  have hl := matrixApproximable_admissible L hL
  have h₁ := (abs_le.mp (fourObjective_perturbation b a c L (admissible_edge_bound L hl))).2
  have h₂ := (abs_le.mp (fourObjective_perturbation b a c N (admissible_edge_bound N hn))).1
  have h₃ := hf L ⟨hL, hLu⟩
  rw [← hbc L hl.1] at h₁
  rw [← hbc N hn.1] at h₂
  linarith

/-- Select a maximizing tuple in the target neighborhood after perturbation.
The bound on the size is chosen before the perturbation. -/
theorem extreme_local_four_maximum
    (Ω : ℕ → Set (Fin 6 → ℝ)) (hdense : ∀ d, 0 < d → Dense (Ω d))
    {U : Set (Moments (Fin 4))} (hU : IsOpen U)
    {M : Moments (Fin 4)}
    (hM : M ∈ {N : Moments (Fin 4) | MatrixApproximable N}.extremePoints ℝ)
    (hMU : M ∈ U) :
    ∃ (d : ℕ) (b : Fin 4 → ℝ) (a : Fin 6 → ℝ) (N : Moments (Fin 4)),
      0 < d ∧ a ∈ Ω d ∧ N ∈ fixedSizeMoments (Fin 4) d ∧ N ∈ U ∧
      IsMaxOn (fourObjective b a) (fixedSizeMoments (Fin 4) d) N ∧
      ∀ L : Moments (Fin 4), MatrixApproximable L → L ∉ U →
        fourObjective b a L < fourObjective b a N := by
  obtain ⟨d, b, a, N, hd, hΩ, hN, hsep⟩ :=
    extreme_local_four_objective Ω hdense hU hM hMU
  obtain ⟨P, hP, hmax⟩ := (fixedSizeMoments_compact (Fin 4) d).exists_isMaxOn
    ⟨N, hN⟩ (fourObjective_continuous b a).continuousOn
  have hlt (L) (hl : MatrixApproximable L) (hu : L ∉ U) :=
    (hsep L hl hu).trans_le (hmax hN)
  refine ⟨d, b, a, P, hd, hΩ, hP, ?_, hmax, hlt⟩
  by_contra hu
  exact (lt_irrefl _) (hlt P (matrixRealizable_approximable P ⟨d, hd, hP⟩) hu)

end SynchronousBinary.Tsirelson
