import SynchronousBinary.Tsirelson.SmallEffects
import SynchronousBinary.Tsirelson.Increasing
import SynchronousBinary.Tsirelson.Moments
import SynchronousBinary.Tsirelson.UnbalancedLimitSelection

/-! Theorem 1.1 for at most three questions, with an explicit strengthening.
The first two projections have a joint reducing subspace of dimension one
or two. Recursing on it and its complement and replacing the compressed
third effect by a convex combination yields an exact block-size bound.
This proof uses the four-question approximation theorem, not exactness at four.
-/
noncomputable section
namespace SynchronousBinary.Tsirelson
open QuantumCorrelations MatrixAnalysis Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

/-- Arbitrary convex weights on 1×1 and 2×2 full matrix models. -/
def threeHull : Set (Moments (Fin 3)) :=
  convexHull ℝ (fixedSizeMoments (Fin 3) 1 ∪ fixedSizeMoments (Fin 3) 2)

/-- Finite matrix triples reduce to a mixture of blocks of size at most two. -/
theorem three_matrix_hull {d : ℕ} (hd : 0 < d)
    (P : Fin 3 → CMatrix d) (hp : ∀ i, IsStarProjection (P i)) :
    matrixMoments P ∈ threeHull := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hl : d ≤ 2
    · apply subset_convexHull ℝ _
      have hm : matrixMoments P ∈ fixedSizeMoments (Fin 3) d :=
        ⟨P, fun i => ⟨(hp i).isIdempotentElem.eq, (hp i).isSelfAdjoint.isHermitian.eq⟩, rfl⟩
      rcases (show d = 1 ∨ d = 2 by omega) with rfl|rfl
      · exact Or.inl hm
      · exact Or.inr hm
    obtain ⟨E, he, he₀, he₁, h₀, h₁⟩ := two_projections_reduce
      (lt_of_not_ge hl) (P 0) (P 1) (hp 0) (hp 1)
    have hc (i : Fin 3) (hi : i ≠ 2) : Commute E (P i) := by
      fin_cases i
      · exact h₀
      · exact h₁
      · exact (hi rfl).elim
    have hc' (i : Fin 3) (hi : i ≠ 2) : Commute (1 - E) (P i) := by
      show (1 - E) * P i = P i * (1 - E)
      rw [sub_mul, mul_sub, one_mul, mul_one, (hc i hi).eq]
    obtain ⟨r, hr, G, hgi, hgf, htr⟩ := exists_projection_frame he he₀
    obtain ⟨s, hs, H, hhi, hhf, hts⟩ := exists_projection_frame he.one_sub
      (sub_ne_zero.mpr he₁.symm)
    have hrs : (r : ℂ) + s = d := by
      rw [← htr, ← hts, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, add_sub_cancel]
    have hrs' : r + s = d := by exact_mod_cast hrs
    have hsR : (r : ℝ) + s = d := by exact_mod_cast hrs'
    have hconv : Convex ℝ threeHull := convex_convexHull _ _
    have hR := three_corner_mem P hp E hc G hgi hgf _ hconv (ih r (by omega) hr)
    have hS := three_corner_mem P hp (1-E) hc' H hhi hhf _ hconv (ih s (by omega) hs)
    have hm := hconv hR hS (show 0 ≤ (r:ℝ)/d by positivity)
      (show 0 ≤ (s:ℝ)/d by positivity)
      (by rw [← add_div, hsR, div_self (by positivity : (d:ℝ) ≠ 0)])
    convert hm using 1
    funext i j
    simp only [matrixMoments, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, one_mul, Matrix.trace_sub, Complex.sub_re]
    field_simp
    ring

/-- All three-question tracial moment matrices, including ones in diffuse
algebras, admit mixtures of blocks of size at most two. -/
theorem three_hull_characterization : D 3 = threeHull := by
  have hclosed : IsClosed threeHull :=
    (compact_convexHull_of_finiteDimensional
      ((fixedSizeMoments_compact (Fin 3) 1).union (fixedSizeMoments_compact (Fin 3) 2))).isClosed
  have happrox : E 3 := E_down (by decide) (by decide) E_four
  apply Set.Subset.antisymm
  · intro m hm
    apply closure_minimal (s := {m : Moments (Fin 3) | MatrixRealizable m}) _
      hclosed ((matrixApproximable_iff_mem_closure m).mp (happrox m hm))
    rintro _ ⟨d, hd, P, hp, rfl⟩
    exact three_matrix_hull hd P (fun i => ⟨(hp i).1, (hp i).2⟩)
  apply convexHull_min _ normal_tracial_moments_compact_convex.2
  have h (n : ℕ) (hn : 0 < n) : fixedSizeMoments (Fin 3) n ⊆ D 3 := by
    rintro _ ⟨P, hp, rfl⟩
    have hm : matrixMoments P ∈ Dfin 3 := by
      rw [Dfin, finite_normal_tracial_moment_set_eq]
      exact matrixRealizable_finiteTracial ⟨n, hn, P, hp, rfl⟩
    obtain ⟨r,_⟩ := hm
    exact ⟨r⟩
  exact Set.union_subset (h 1 one_pos) (h 2 (by decide))

theorem exact_three : Exact 3 := by
  unfold Exact
  rw [three_hull_characterization, Dfin, finite_normal_tracial_moment_set_eq]
  apply convexHull_min _ finiteTracialRealizable_convex
  rintro m (⟨P, hp, h⟩ | ⟨P, hp, h⟩)
  · exact matrixRealizable_finiteTracial ⟨1, one_pos, P, hp, h⟩
  · exact matrixRealizable_finiteTracial ⟨2, by decide, P, hp, h⟩

theorem exact_two : Exact 2 := exact_down (by decide) (by decide) exact_three

theorem exact_one : Exact 1 := exact_down (by decide) (by decide) exact_two

end SynchronousBinary.Tsirelson
