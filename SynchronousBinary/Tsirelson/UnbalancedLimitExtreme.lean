import SynchronousBinary.Tsirelson.UnbalancedLimitReduction
import SynchronousBinary.Tsirelson.UnbalancedLimitComplement
import SynchronousBinary.MatrixIdempotentRanks

/-! Section 3.4. Reduction of unbalanced extreme realization to the generic
rank assertion (3.5) of Proposition 3.3. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open MatrixAnalysis

/-- The precise part of Proposition 3.3 needed in Section 3.4.
Neither openness nor the stronger stability conclusion is used here. -/
def GenericFourRank : Prop :=
  ∀ D : ℕ, 0 < D → ∃ Ω : Set (Fin 6 → ℝ), Dense Ω ∧
    ∀ k : ℕ, 0 < k → k ≤ D → ∀ a ∈ Ω, ∀ P : Fin 4 → CMatrix k,
    (∀ i, IsMatrixProjection (P i)) → IrreducibleFour P → StationaryFour a P →
    (∑ i, (P i).rank) < 2 * k → ∑ i, (((P i).rank : ℝ) - (k : ℝ) / 2)^2 = 1

private theorem below_two_realization (hg : GenericFourRank)
    {M : Moments (Fin 4)} (hm : M ∈ {N : Moments (Fin 4) | MatrixApproximable N}.extremePoints ℝ)
    (hs : ∑ i, M i i < 2) :
    ∃ d : ℕ, 0 < d ∧ M ∈ fixedSizeMoments (Fin 4) d ∧
      ∑ i, (M i i - 1 / 2)^2 = 1 / (d : ℝ)^2 := by
  classical
  choose Ω hΩ hgen using hg
  let O (D : ℕ) := if hd : 0 < D then Ω D hd else Set.univ
  have ho (D : ℕ) (hd : 0 < D) : Dense (O D) := by
    simp only [O, dif_pos hd]
    exact hΩ D hd
  apply unbalanced_limit_realization
  · by_contra! hn
    norm_num [hn] at hs
  rw [mem_closure_iff]
  intro U hu hmu
  let V : Set (Moments (Fin 4)) := {N | ∑ i, N i i < 2}
  have hv : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨D, k, a, P, hk, hkD, ha, hp, hir, hst, hmU, hmV⟩ :=
    extreme_local_irreducible_stationary O ho (hu.inter hv) hm ⟨hmu, hs⟩
  have hd := hk.trans_le hkD
  simp only [O, dif_pos hd] at ha
  have he (i) : matrixMoments P i i = ((P i).rank : ℝ) / k := by
    rw [matrixMoments, (hp i).1, matrixIdempotent_trace_eq_rank
      (show IsIdempotentElem (P i) from (hp i).1), Complex.natCast_re]
  change ∑ i, matrixMoments P i i < 2 at hmV
  simp_rw [he] at hmV
  rw [← Finset.sum_div, div_lt_iff₀ (by positivity)] at hmV
  have hid := hgen D hd k hk hkD a ha P hp hir hst (by exact_mod_cast hmV)
  refine ⟨matrixMoments P, hmU, k, hk, ⟨P, hp, rfl⟩, ?_⟩
  have hnorm (i) : (matrixMoments P i i - 1/2)^2 =
      (((P i).rank : ℝ) - k/2)^2 / (k : ℝ)^2 := by
    rw [he]
    field_simp
  simp_rw [hnorm]
  rw [← Finset.sum_div, hid]

/-- From the generic stationary rank identity to the exact size in (3.9),
including the reduction by complements and their removal. -/
theorem unbalanced_extreme_of_generic_rank (hg : GenericFourRank) :
    ∀ M ∈ (D 4).extremePoints ℝ, (∃ i, M i i ≠ 1 / 2) →
      ∃ d : ℕ, 0 < d ∧ M ∈ fixedSizeMoments (Fin 4) d ∧
        ∑ i, (M i i - 1 / 2)^2 = 1 / (d : ℝ)^2 := by
  intro M hm hne
  rw [D_four_eq_approximable] at hm
  let b (i) := decide (M i i ≤ 1 / 2)
  have he (i) : complementMoments b M i i = min (M i i) (1 - M i i) := by
    rw [complementMoments_diagonal]
    by_cases h : M i i ≤ 1 / 2
    · rw [if_pos (show b i = true from decide_eq_true h), min_eq_left (by linarith)]
    · rw [if_neg (show b i ≠ true by exact fun he => h (of_decide_eq_true he)), min_eq_right (by linarith)]
  have hs : ∑ i, complementMoments b M i i < 2 := by
    obtain ⟨j, hj⟩ := hne
    rw [show (2 : ℝ) = ∑ _ : Fin 4, (1/2 : ℝ) by norm_num]
    apply Finset.sum_lt_sum
    · intro i _
      rw [he, min_le_iff]
      rcases le_total (M i i) (1/2) with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · refine ⟨j, Finset.mem_univ j, ?_⟩
      rw [he, min_lt_iff]
      rcases lt_or_gt_of_ne hj with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
  obtain ⟨d, hd, hreal, hdist⟩ :=
    below_two_realization hg (complementMoments_extreme b hm) hs
  have hreal' := complementMoments_fixedSize b hd hreal
  rw [complementMoments_involution] at hreal'
  simp_rw [complementMoments_bias] at hdist
  exact ⟨d, hd, hreal', hdist⟩

end SynchronousBinary.Tsirelson
