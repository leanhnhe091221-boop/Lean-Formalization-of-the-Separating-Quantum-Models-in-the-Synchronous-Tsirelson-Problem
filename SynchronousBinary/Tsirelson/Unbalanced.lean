import SynchronousBinary.Tsirelson.UnbalancedLimit
import SynchronousBinary.Tsirelson.UnbalancedStable
import SynchronousBinary.MatrixIdempotentRanks
import Mathlib.Tactic.FieldSimp

/-! The size and divisibility assertions in Section 3.4, including the
passage from limits of rank-constrained tuples to an actual realizing tuple. -/
noncomputable section
namespace SynchronousBinary.Tsirelson

/-- The odd and even diagonal patterns in Theorem 1.3(i). The disjunction
for odd sizes is inside the universal quantifier. -/
def MarginalPattern (t : Fin 4 → ℝ) (d : ℕ) : Prop :=
  (Odd d ∧ ∀ i, t i = 1/2 + 1/(2*d) ∨ t i = 1/2 - 1/(2*d)) ∨
  (Even d ∧ 2 ≤ d ∧ ∃ j, (t j = 1/2 + 1/d ∨ t j = 1/2 - 1/d) ∧
    ∀ i, i ≠ j → t i = 1/2)

theorem fixedSize_marginals {ι : Type*} {M : Moments ι} {d : ℕ}
    (hm : M ∈ fixedSizeMoments ι d) :
    ∃ r : ι → ℕ, ∀ i, M i i = (r i : ℝ) / d := by
  obtain ⟨P, hp, rfl⟩ := hm
  refine ⟨fun i => (P i).rank, fun i => ?_⟩
  rw [matrixMoments, (hp i).1, MatrixAnalysis.matrixIdempotent_trace_eq_rank
    (show IsIdempotentElem (P i) from (hp i).1), Complex.natCast_re]

theorem marginal_pattern {t : Fin 4 → ℝ} {d : ℕ} (hd : 0 < d)
    (r : Fin 4 → ℕ) (hr : ∀ i, t i = (r i : ℝ) / d)
    (hs : ∑ i, (t i - 1/2)^2 = 1/(d : ℝ)^2) :
    MarginalPattern t d := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  let u : Fin 4 → ℤ := fun i => 2 * (r i : ℤ) - d
  have hu : ∑ i, (u i)^2 = 4 := by
    have ht : ∑ i, ((u i : ℝ))^2 = 4 := by
      have h (i) : ((u i : ℝ))^2 = 4 * (d : ℝ)^2 * (t i - 1/2)^2 := by
        rw [hr]
        simp only [u, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
        field_simp
        ring
      simp_rw [h]
      rw [← Finset.mul_sum, hs]
      field_simp
    exact_mod_cast ht
  have hb (i) : -2 ≤ u i ∧ u i ≤ 2 := by
    have h : u i ^ 2 ≤ 4 :=
      (Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg (u j))
        (Finset.mem_univ i)).trans_eq hu
    constructor <;> nlinarith only [h]
  rcases Nat.even_or_odd d with he | ho
  · right
    refine ⟨he, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := he
      omega
    obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
      by_contra! hz
      simp [hz] at hu
    refine ⟨j, ?_, ?_⟩
    have hc : u j = 2 ∨ u j = -2 := by
      obtain ⟨k, hk⟩ := he
      have h := hb j
      dsimp [u] at *
      omega
    · have hj' : (u j : ℝ) = 2 ∨ (u j : ℝ) = -2 := by exact_mod_cast hc
      rw [hr]
      simp only [u, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hj'
      rcases hj' with hp | hn
      · left; field_simp; linarith
      · right; field_simp; linarith
    · intro i hij
      have hj' : (u j)^2 = 4 := by
        have h := hb j
        obtain ⟨k, hk⟩ := he
        have hc : u j = 2 ∨ u j = -2 := by dsimp [u] at *; omega
        rcases hc with hh | hh <;> rw [hh] <;> norm_num
      have hzero : ∑ k ∈ Finset.univ.erase j, u k ^ 2 = 0 := by
        have h := Finset.sum_erase_add _ (fun k => u k ^ 2) (Finset.mem_univ j)
        linarith
      have hi : u i = 0 := by
        have hi2 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (u k))).mp
          hzero i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
        exact sq_eq_zero_iff.mp hi2
      have hi' : (2 : ℝ) * r i - d = 0 := by unfold u at hi; exact_mod_cast hi
      rw [hr]
      field_simp
      linarith
  · left
    refine ⟨ho, fun i => ?_⟩
    obtain ⟨k, hk⟩ := ho
    have h := hb i
    have hc : u i = 1 ∨ u i = -1 := by dsimp [u] at *; omega
    have hi : (u i : ℝ) = 1 ∨ (u i : ℝ) = -1 := by exact_mod_cast hc
    rw [hr]
    simp only [u, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hi
    rcases hi with hp | hn
    · left; field_simp; linarith
    · right; field_simp; linarith

private theorem dvd_of_integral_gap {d D : ℕ} (hd : 0 < d) (hD : 0 < D)
    (x : ℤ) (h : (x : ℝ) / D = 1/(d : ℝ)) : d ∣ D := by
  have he : (D : ℝ) = (d : ℝ) * x := by
    field_simp at h
    linarith
  exact Int.natCast_dvd_natCast.mp ⟨x, by exact_mod_cast he⟩

/-- Any realizing size is a multiple of the size determined by a marginal pattern. -/
theorem MarginalPattern.dvd {t : Fin 4 → ℝ} {d D : ℕ} (hp : MarginalPattern t d)
    (hd : 0 < d) (hD : 0 < D) (q : Fin 4 → ℕ) (hq : ∀ i, t i = (q i : ℝ) / D) :
    d ∣ D := by
  rcases hp with ⟨_, ho⟩ | ⟨_, _, j, hj, hr⟩
  · rcases ho 0 with h | h
    · apply dvd_of_integral_gap hd hD (2 * (q 0 : ℤ) - D)
      rw [hq] at h
      push_cast
      field_simp at h ⊢
      linarith
    · apply dvd_of_integral_gap hd hD ((D : ℤ) - 2 * q 0)
      rw [hq] at h
      push_cast
      field_simp at h ⊢
      linarith
  · obtain ⟨i, hi⟩ := exists_ne j
    have h0 := hr i hi
    rw [hq] at h0 hj
    rcases hj with h | h
    · apply dvd_of_integral_gap hd hD ((q j : ℤ) - q i)
      push_cast
      rw [sub_div, h, h0]
      ring
    · apply dvd_of_integral_gap hd hD ((q i : ℤ) - q j)
      push_cast
      rw [sub_div, h, h0]
      ring

/-- Algebraic conclusion of Section 3.4 for any limit of tuples satisfying
(3.5). The hypotheses explicitly isolate the preceding selection argument. -/
theorem unbalanced_least_size {M : Moments (Fin 4)}
    (hM : ∃ i, M i i ≠ 1 / 2)
    (happrox : M ∈ closure {N : Moments (Fin 4) | ∃ d : ℕ, 0 < d ∧
      N ∈ fixedSizeMoments (Fin 4) d ∧ ∑ i, (N i i - 1 / 2)^2 = 1 / (d : ℝ)^2}) :
    ∃ d : ℕ, 0 < d ∧ M ∈ fixedSizeMoments (Fin 4) d ∧
      (d : ℝ) = (Real.sqrt (∑ i, (M i i - 1 / 2)^2))⁻¹ ∧
      MarginalPattern (fun i => M i i) d ∧
      ∀ D : ℕ, 0 < D → M ∈ fixedSizeMoments (Fin 4) D → d ∣ D ∧ d ≤ D := by
  obtain ⟨d, hd, hm, hs⟩ := unbalanced_limit_realization hM happrox
  obtain ⟨r, hr⟩ := fixedSize_marginals hm
  have hp := marginal_pattern (t := fun i => M i i) hd r hr hs
  refine ⟨d, hd, hm, ?_, hp, ?_⟩
  · rw [hs, one_div, Real.sqrt_inv, inv_inv, Real.sqrt_sq (by positivity)]
  · intro D hD hM'
    obtain ⟨q, hq⟩ := fixedSize_marginals hM'
    have h := hp.dvd hd hD q hq
    exact ⟨h, Nat.le_of_dvd hD h⟩

end SynchronousBinary.Tsirelson
