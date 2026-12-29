import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-! The Ferrers transpose of rounded column heights recovers each original
tail mass up to the rounding error, uniformly for every power moment. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn

open Finset
variable {D : ℕ}

/-- Writing a monotone test function by its successive differences lets us
pair it directly with the masses above each level. -/
private theorem sum_levels {ι : Type*} [Fintype ι] (h : ι → ℕ) (hh : ∀ i, h i ≤ D)
    (w : ι → ℝ) (hw : ∑ i, w i = 1) (g : ℕ → ℝ) :
    (∑ i, g (h i) * w i) = g 0 + ∑ p : Fin D,
      (g (p.val+1) - g p.val) * (∑ i, if p.val < h i then w i else 0) := by
  have expand (i : ι) : g (h i) = g 0 + ∑ p : Fin D,
      if p.val < h i then g (p.val+1) - g p.val else 0 := by
    have cut (j : ℕ) :
        (if j < h i then g (j+1) - g j else 0) =
          g (min (j+1) (h i)) - g (min j (h i)) := by
      split
      · next hj => rw [min_eq_left hj, min_eq_left hj.le]
      · next hj => rw [min_eq_right (by omega), min_eq_right (by omega), sub_self]
    rw [Fin.sum_univ_eq_sum_range
      (fun j => if j < h i then g (j+1) - g j else 0)]
    simp_rw [cut]
    rw [sum_range_sub (fun j => g (min j (h i))), min_eq_right (hh i), Nat.zero_min]
    ring
  calc
    _ = ∑ i, (g 0 + ∑ p : Fin D, if p.val < h i then g (p.val+1) - g p.val else 0) * w i :=
      sum_congr rfl fun i _ => congrArg (· * w i) (expand i)
    _ = _ := by
      simp only [add_mul, sum_mul, sum_add_distrib]
      rw [← mul_sum, hw, mul_one, sum_comm]
      congr 1
      apply sum_congr rfl
      intro p _
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by split <;> simp

private theorem initial_weight (n : ℕ) (hn : n ≤ D) :
    (∑ r : Fin D, if r.val < n then 1 / (D:ℝ) else 0) = n / (D:ℝ) := by
  have hc : (univ.filter fun r : Fin D => r.val < n).card = n := by
    obtain rfl|h := hn.eq_or_lt
    · simp
    · let j : Fin D := ⟨n,h⟩
      rw [show (univ.filter (fun r : Fin D => r.val < n)) = Iio j by
        ext r; simp [Fin.lt_def,j], Fin.card_Iio]
  rw [← sum_filter,sum_const,hc,nsmul_eq_mul,mul_one_div]

private def rowSize (f : Fin D → Fin (D+1)) (r : Fin D) : ℕ :=
  (univ.filter fun p => r.val < (f p).val).card

private lemma rowSize_le (f : Fin D → Fin (D+1)) (r : Fin D) : rowSize f r ≤ D := by
  simpa [rowSize] using
    (card_filter_le (univ : Finset (Fin D)) (fun p => r.val < (f p).val))

/-- A column belongs to the initial segment in row r precisely when it
reaches r. This is the Ferrers transpose, including empty and full rows. -/
private lemma rowSize_iff (f : Fin D → Fin (D+1)) (hf : Antitone f) (p r : Fin D) :
    p.val < rowSize f r ↔ r.val < (f p).val := by
  let s := univ.filter (fun q => r.val < (f q).val)
  constructor
  · intro h
    by_contra! hn
    have hs : s ⊆ Iio p := by
      intro q hq
      rw [mem_Iio]
      by_contra! hq'
      have hqp : (f q).val ≤ (f p).val := hf hq'
      exact (not_lt.mpr (hqp.trans hn)) (mem_filter.mp hq).2
    have hc := card_le_card hs
    rw [Fin.card_Iio] at hc
    exact (not_lt.mpr hc) h
  · intro h
    have hs : Iic p ⊆ s := by
      intro q hq
      exact mem_filter.mpr ⟨mem_univ _,h.trans_le (hf (mem_Iic.mp hq))⟩
    have hc := card_le_card hs
    rw [Fin.card_Iic] at hc
    exact hc

private theorem floor_error (hD : 0 < D) (x : ℝ) (hx : 0 ≤ x) :
    |(⌊(D:ℝ) * x⌋₊ : ℝ) / D - x| ≤ (1:ℝ)/D := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have he : (⌊(D:ℝ) * x⌋₊ : ℝ) / D ≤ x := by
    rw [div_le_iff₀ hd, mul_comm x]
    exact Nat.floor_le (mul_nonneg hd.le hx)
  rw [abs_of_nonpos (sub_nonpos.mpr he), neg_sub, sub_le_iff_le_add, ← add_div,
    le_div_iff₀ hd, mul_comm x, add_comm]
  exact (Nat.lt_floor_add_one _).le

private theorem level_error (hD : 0 < D) (g : ℕ → ℝ) (hg : Monotone g)
    (hbound : g D - g 0 ≤ 1) (x : Fin D → ℝ) (hx : ∀ p, 0 ≤ x p) :
    |(∑ p : Fin D, (g (p.val+1) - g p.val) * ((⌊(D:ℝ) * x p⌋₊ : ℝ) / D)) -
      ∑ p : Fin D, (g (p.val+1) - g p.val) * x p| ≤ (1:ℝ)/D := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ p : Fin D, (g (p.val+1) - g p.val) * (1 / (D:ℝ)) := by
      refine sum_le_sum fun p _ => ?_
      have hm : 0 ≤ g (p.val+1) - g p.val := sub_nonneg.mpr (hg (Nat.le_succ _))
      rw [← mul_sub, abs_mul, abs_of_nonneg hm]
      exact mul_le_mul_of_nonneg_left (floor_error hD _ (hx p)) hm
    _ ≤ _ := by
      rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun j => g (j+1) - g j),
        sum_range_sub g]
      exact mul_le_of_le_one_left (by positivity) hbound

/-- Floor a probability histogram after transposing its Ferrers diagram.
The second transpose has all power moments within one grid spacing of
the original law. -/
theorem count_twice (hD : 0 < D) (m : Fin (D+1) → ℝ)
    (hm : ∀ a, 0 ≤ m a) (ht : ∑ a, m a = 1) (f : Fin D → Fin (D+1))
    (hf : ∀ p, (f p).val = ⌊(D:ℝ) * (∑ a : Fin (D+1), if p.val < a.val then m a else 0)⌋₊)
    (k : ℕ) :
    |(∑ r : Fin D, ((∑ p : Fin D, if r.val < (f p).val then 1 / (D:ℝ) else 0)^k) *
      (1 / (D:ℝ))) - ∑ a : Fin (D+1), ((a.val:ℝ) / D)^k * m a| ≤ (1:ℝ)/D := by
  let t (p : Fin D) := ∑ a : Fin (D+1), if p.val < a.val then m a else 0
  have htn (p) : 0 ≤ t p := sum_nonneg fun a _ => by split <;> simp [hm a]
  have htf : Antitone f := by
    intro p q hpq
    change (f q).val ≤ (f p).val
    rw [hf, hf]
    apply Nat.floor_mono
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine sum_le_sum fun a _ => ?_
    split
    · next h => rw [if_pos (lt_of_le_of_lt (show p.val ≤ q.val from hpq) h)]
    · split <;> simp [hm a]
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hu : (∑ _ : Fin D, 1 / (D:ℝ)) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div, div_self hd.ne']
  let g (j : ℕ) := ((j:ℝ) / D)^k
  have hg : Monotone g := by
    intro i j hij
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hd.le) _
  have hb : g D - g 0 ≤ 1 := by
    have h0 : 0 ≤ g 0 := by unfold g; positivity
    unfold g at *
    rw [div_self hd.ne', one_pow]
    exact sub_le_self _ h0
  have hrow (r : Fin D) :
      (∑ p : Fin D, if r.val < (f p).val then 1 / (D:ℝ) else 0)^k = g (rowSize f r) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
    rfl
  have htail (p : Fin D) :
      (∑ r : Fin D, if p.val < rowSize f r then 1 / (D:ℝ) else 0) =
        (⌊(D:ℝ) * t p⌋₊ : ℝ) / D := by
    simp_rw [rowSize_iff f htf p]
    rw [initial_weight _ (Nat.le_of_lt_succ (f p).isLt), hf]
  simp_rw [hrow]
  change |(∑ r, g (rowSize f r) * (1 / (D:ℝ))) -
    ∑ a, g a.val * m a| ≤ (1:ℝ)/D
  rw [sum_levels (rowSize f) (rowSize_le f) _ hu g,
    sum_levels Fin.val (fun a => Nat.le_of_lt_succ a.isLt) m ht g,
    add_sub_add_left_eq_sub]
  simp_rw [htail]
  exact level_error hD g hg hb t htn

end SynchronousBinary.Tsirelson.Weighted.Horn
