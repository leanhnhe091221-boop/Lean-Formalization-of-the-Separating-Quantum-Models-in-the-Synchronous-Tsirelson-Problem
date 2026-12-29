import SynchronousBinary.Tsirelson.AppendixB2Window

/-! Identification of the integer certificate with the normalized rational trial
calculation for (15.2), including all exterior entries of the commutators. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixB
set_option maxHeartbeats 800000
variable {v w : List ℤ}

private theorem pair_sum (X Y : ℤ → ℤ → ℝ)
    (hz : ∀ i j, i ∉ window ∨ j ∉ window → Y j i = 0) :
    tracePair X Y = ∑ i ∈ window, ∑ j ∈ window, X i j * Y j i := by
  unfold tracePair
  rw [tsum_eq_sum (s := window ×ˢ window), Finset.sum_product]
  rintro ⟨i,j⟩ h
  rw [Finset.mem_product] at h
  simp only [hz i j (not_and_or.mp h), mul_zero]

private def pairTerm (u v : ℤ → ℝ) (i j : ℤ) : ℝ :=
  pathTerm u v i j +
    (1/2) * (rankOne u i j * halfComm 1 v j i) -
    (5/4) * (rankOne u i j * halfComm 0 v j i) -
    (5/8) * (halfComm 1 u i j * halfComm 0 v j i)

private theorem rawForm_window (hl : v.length = 96) (hk : w.length = 96) :
    rawForm (trialVec v) (trialVec w) =
      ∑ i ∈ window, ((5/8) * skewTerm (trialVec v) (trialVec w) i +
        ∑ j ∈ window, pairTerm (trialVec v) (trialVec w) i j) := by
  have hp (z : ℤ × ℤ) (hz : z ∉ window ×ˢ window) :
      pathTerm (trialVec v) (trialVec w) z.1 z.2 = 0 := by
    rw [Finset.mem_product] at hz
    rcases not_and_or.mp hz with hi | hj
    · rw [window_mem] at hi
      simp [pathTerm, trial_outside hl (show z.1 < -48 ∨ 47 < z.1 by omega)]
    · rw [window_mem] at hj
      simp [pathTerm, trial_outside hk (show z.2 < -48 ∨ 47 < z.2 by omega)]
  have hs (i : ℤ) (hi : i ∉ window) : skewTerm (trialVec v) (trialVec w) i = 0 := by
    rw [window_mem] at hi
    simp [skewTerm, skewJ, rankOne, trial_outside hl (show i < -48 ∨ 47 < i by omega)]
  have hz (b i j : ℤ) (h : i ∉ window ∨ j ∉ window) : halfComm b (trialVec w) j i = 0 :=
    halfComm_outside hk b h.symm
  rw [rawForm, tsum_eq_sum hp, Finset.sum_product, tsum_eq_sum hs,
    pair_sum _ _ (hz 1), pair_sum _ _ (hz 0), pair_sum _ _ (hz 0)]
  simp only [pairTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem intPath_eq (hn : 0 < normSq v) (hm : 0 < normSq w) (i j : ℤ) :
    (intPath v w i j : ℝ) =
      (intNorm v : ℝ) * intNorm w * pathTerm (trialVec v) (trialVec w) i j := by
  unfold intPath pathTerm
  split
  · simp
  · rw [Int.cast_mul, Int.cast_pow, Int.cast_pow, site_square hn, site_square hm]
    ring

theorem intSkew_eq (hl : v.length = 96) (hn : 0 < normSq v) (hm : 0 < normSq w) (i : ℤ) :
    (intSkew v w i : ℝ) =
      gapScale * (intNorm v : ℝ) * intNorm w * skewTerm (trialVec v) (trialVec w) i := by
  unfold intSkew skewTerm
  rw [Int.cast_mul, Int.cast_mul, intJ_eq hl hn]
  split <;> push_cast <;> simp only [site_square hm] <;> ring

private theorem intPair_eq (hl : v.length = 96) (hn : 0 < normSq v)
    (hk : w.length = 96) (hm : 0 < normSq w) (i j : ℤ) :
    (intPair v w i j : ℝ) =
      16 * (gapScale : ℝ)^2 * intNorm v * intNorm w * pairTerm (trialVec v) (trialVec w) i j := by
  unfold intPair pairTerm
  dsimp only
  push_cast
  rw [site_product hn, intComm_eq hk hm, intComm_eq hk hm, intComm_eq hl hn, intPath_eq hn hm]
  ring

theorem intRaw_eq (hl : v.length = 96) (hn : 0 < normSq v)
    (hk : w.length = 96) (hm : 0 < normSq w) :
    (intRaw v w : ℝ) = 16 * (gapScale : ℝ)^2 * intNorm v * intNorm w *
      rawForm (trialVec v) (trialVec w) := by
  rw [intRaw, allRows_window, rawForm_window hl hk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_ofNat, intSkew_eq hl hn hm,
    allRows_window, mul_add, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · ring
  · exact Finset.sum_congr rfl fun j _ => intPair_eq hl hn hk hm i j

theorem intSym_eq (hl : v.length = 96) (hn : 0 < normSq v)
    (hk : w.length = 96) (hm : 0 < normSq w) :
    ((intRaw v w + intRaw w v : ℤ) : ℝ) =
      (intDenom v w : ℝ) * centralForm (trialVec v) (trialVec w) := by
  rw [Int.cast_add, intRaw_eq hl hn hk hm, intRaw_eq hk hm hl hn]
  unfold centralForm intDenom
  push_cast
  ring

theorem IntEnclosure.bound {m : ℤ} (h : IntEnclosure v w m)
    (hl : v.length = 96) (hn : 0 < normSq v) (hk : w.length = 96) (hm : 0 < normSq w) :
    |10^23 * centralForm (trialVec v) (trialVec w) - m| < 1 := by
  have hd : 0 < (intDenom v w : ℝ) := by
    have hg : 0 < gapScale := by decide +kernel
    unfold intDenom
    rw [Int.cast_mul, Int.cast_mul, intNorm_eq, intNorm_eq]
    positivity
  have he : |10^23 * ((intRaw v w + intRaw w v : ℤ) : ℝ) - (m : ℝ) * intDenom v w| <
      |(intDenom v w : ℝ)| := by
    rw [← Int.cast_mul, show (10 : ℝ)^23 = ((10^23 : ℤ) : ℝ) by norm_num,
      ← Int.cast_mul, ← Int.cast_sub, ← Int.cast_abs, ← Int.cast_abs,
      ← Int.natCast_natAbs, ← Int.natCast_natAbs, Int.cast_natCast, Int.cast_natCast]
    exact_mod_cast h
  rw [intSym_eq hl hn hk hm, abs_of_pos hd] at he
  apply lt_of_mul_lt_mul_right _ hd.le
  nth_rw 1 [← abs_of_pos hd]
  rw [← abs_mul, one_mul, sub_mul, mul_assoc, mul_comm (centralForm _ _)]
  exact he

end SynchronousBinary.Tsirelson.AppendixB
