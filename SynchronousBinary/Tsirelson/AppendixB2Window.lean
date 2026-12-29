import SynchronousBinary.Tsirelson.AppendixB2Data
import SynchronousBinary.Tsirelson.AppendixB2Lipschitz
import SynchronousBinary.Tsirelson.AppendixBResidual

/-! Zero extension to the integer line. The larger interval [-50,49] contains
every nonzero row or column of the two commutators of a trial vector. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixB

def trialVec (v : List ℤ) (i : ℤ) : ℝ :=
  (site v i : ℝ) / Real.sqrt (normSq v : ℝ)

def window : Finset ℤ := (Finset.range 100).image (fun k : ℕ => (k : ℤ) - 50)

theorem window_mem (i : ℤ) : i ∈ window ↔ -50 ≤ i ∧ i ≤ 49 := by
  simp only [window, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · intro h
    exact ⟨(i+50).toNat, by omega, by omega⟩

theorem allRows_window (f : ℤ → ℤ) : (allRows f : ℝ) = ∑ i ∈ window, (f i : ℝ) := by
  have hi : Function.Injective (fun k : ℕ => (k : ℤ) - 50) := by intro i j h; simp only at h; omega
  unfold allRows window
  rw [Int.cast_sum, Finset.sum_image hi.injOn]

theorem intNorm_eq (v : List ℤ) : (intNorm v : ℝ) = (normSq v : ℝ) := by
  unfold intNorm allRows normSq rows
  simp only [Int.cast_sum, Int.cast_pow, Rat.cast_sum, Rat.cast_pow, Rat.cast_intCast]

theorem trial_outside {v : List ℤ} (hl : v.length = 96) {i : ℤ}
    (h : i < -48 ∨ 47 < i) : trialVec v i = 0 := by
  simp [trialVec, site_outside hl h]

theorem trial_norm {v : List ℤ} (hl : v.length = 96) (hn : 0 < normSq v) :
    HasSum (fun i => trialVec v i ^ 2) 1 := by
  have hz (i : ℤ) (hi : i ∉ window) : trialVec v i ^ 2 = 0 := by
    rw [window_mem] at hi
    rw [trial_outside hl (by omega : i < -48 ∨ 47 < i)]
    norm_num
  have he : ∑ i ∈ window, trialVec v i ^ 2 = 1 := by
    have hnp : 0 < (normSq v : ℝ) := by positivity
    have hN : (∑ i ∈ window, (site v i : ℝ)^2) = (normSq v : ℝ) := by
      rw [← intNorm_eq, intNorm, allRows_window]
      simp only [Int.cast_pow]
    simp only [trialVec, div_pow, Real.sq_sqrt hnp.le, ← Finset.sum_div, hN, div_self hnp.ne']
  exact he ▸ (hasSum_sum_of_ne_finset_zero hz)

theorem near_of_squares {u v : ℤ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hu : HasSum (fun i => u i ^ 2) 1) (hv : HasSum (fun i => v i ^ 2) 1)
    (hs : Summable (fun i => (u i - v i)^2)) (he : (∑' i, (u i - v i)^2) ≤ d^2) :
    Near u v 1 d := by
  refine ⟨⟨zero_le_one, ?_⟩, ⟨zero_le_one, ?_⟩, ⟨hd, ?_⟩⟩
  · intro s; rw [one_pow]; exact sum_le_hasSum s (fun _ _ => sq_nonneg _) hu
  · intro s; rw [one_pow]; exact sum_le_hasSum s (fun _ _ => sq_nonneg _) hv
  · intro s; exact (hs.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans he

private theorem all_gaps : ∀ k : Fin 101, k.val ≠ 0 →
    gapScale % (k.val : ℤ) = 0 := by decide +kernel

private theorem gap_divides {d : ℤ} (hd : d ≠ 0) (h : -100 ≤ d ∧ d ≤ 100) :
    d ∣ gapScale := by
  rw [← abs_dvd, ← Int.natCast_natAbs]
  exact Int.dvd_of_emod_eq_zero (all_gaps ⟨d.natAbs, by omega⟩ (by simp [hd]))

theorem gapQuot_eq {i j : ℤ} (hi : -48 ≤ i ∧ i ≤ 47) (hj : -48 ≤ j ∧ j ≤ 47) :
    (gapQuot i j : ℝ) = (gapScale : ℝ) / ((zig j - zig i : ℤ) : ℝ) := by
  have h : -100 ≤ zig j - zig i ∧ zig j - zig i ≤ 100 := by
    unfold zig
    split_ifs <;> omega
  unfold gapQuot
  by_cases hz : zig j - zig i = 0
  · simp [hz]
  apply (eq_div_iff (by exact_mod_cast hz : ((zig j - zig i : ℤ) : ℝ) ≠ 0)).mpr
  rw [← Int.cast_mul, Int.ediv_mul_cancel (gap_divides hz h)]

variable {v w : List ℤ} {i j : ℤ}

theorem site_square (hn : 0 < normSq v) (i : ℤ) :
    (site v i : ℝ)^2 = (intNorm v : ℝ) * trialVec v i ^ 2 := by
  have hnp : 0 < (normSq v : ℝ) := by positivity
  rw [trialVec, div_pow, Real.sq_sqrt hnp.le, intNorm_eq, mul_div_cancel₀ _ hnp.ne']

theorem site_product (hn : 0 < normSq v) (i j : ℤ) :
    (site v i : ℝ) * site v j = (intNorm v : ℝ) * rankOne (trialVec v) i j := by
  have hnp : 0 < (normSq v : ℝ) := by positivity
  rw [rankOne, trialVec, trialVec, div_mul_div_comm, ← pow_two, Real.sq_sqrt hnp.le,
    intNorm_eq, mul_div_cancel₀ _ hnp.ne']

theorem intJ_eq (hl : v.length = 96) (hn : 0 < normSq v) (i j : ℤ) :
    (intJ v i j : ℝ) = gapScale * (intNorm v : ℝ) * skewJ (trialVec v) i j := by
  unfold intJ skewJ
  rw [Int.cast_mul, Int.cast_mul, site_product hn]
  by_cases hi : -48 ≤ i ∧ i ≤ 47
  · by_cases hj : -48 ≤ j ∧ j ≤ 47
    · rw [gapQuot_eq hi hj]
      ring
    · simp [rankOne, trial_outside hl (show j < -48 ∨ 47 < j by omega)]
  · simp [rankOne, trial_outside hl (show i < -48 ∨ 47 < i by omega)]

theorem intComm_eq (hl : v.length = 96) (hn : 0 < normSq v) (b i j : ℤ) :
    (intComm b v i j : ℝ) = gapScale * (intNorm v : ℝ) * halfComm b (trialVec v) i j := by
  rw [intComm, Int.cast_sub, intJ_eq hl hn, intJ_eq hl hn, halfComm, mul_sub]

private theorem shifted_outside {i : ℤ} (h : i ∉ window) (b : ℤ) :
    (i < -48 ∨ 47 < i) ∧ (mate b i < -48 ∨ 47 < mate b i) := by
  rw [window_mem] at h
  unfold mate
  split <;> omega

theorem halfComm_outside (hl : v.length = 96) (b : ℤ) (h : i ∉ window ∨ j ∉ window) :
    halfComm b (trialVec v) i j = 0 := by
  rcases h with h | h <;>
    simp [halfComm, skewJ, rankOne, trial_outside hl (shifted_outside h b).1,
      trial_outside hl (shifted_outside h b).2]

end SynchronousBinary.Tsirelson.AppendixB
