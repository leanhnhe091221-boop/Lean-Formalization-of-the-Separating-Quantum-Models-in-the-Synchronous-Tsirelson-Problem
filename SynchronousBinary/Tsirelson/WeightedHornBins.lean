import SynchronousBinary.Tsirelson.WeightedHornQuantile

/-! Averaging a bounded monotone eigenvalue function on equal intervals.
The error in each power moment is bounded by the total variation times
a Lipschitz constant and the mesh size, also for discontinuous laws. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open MeasureTheory Filter
open scoped Topology Interval
set_option maxHeartbeats 1300000

variable {q : ℝ → ℝ} {K : ℝ} {n : ℕ}

def grid (n j : ℕ) : ℝ := (j:ℝ) / n

def average (q : ℝ → ℝ) (n j : ℕ) : ℝ :=
  n * ∫ t in grid n j..grid n (j+1), q t

theorem step (n j : ℕ) : grid n (j+1) - grid n j = 1 / (n:ℝ) := by
  simp only [grid, Nat.cast_add, Nat.cast_one]
  ring

theorem grid_le (n j : ℕ) : grid n j ≤ grid n (j+1) :=
  sub_nonneg.mp (by rw [step]; positivity)

theorem average_mem (hq : Monotone q) (hn : 0 < n) (j : ℕ) :
    q (grid n j) ≤ average q n j ∧ average q n j ≤ q (grid n (j+1)) := by
  have h := grid_le n j
  have hl := intervalIntegral.integral_mono_on (μ := volume) h
    (intervalIntegrable_const (c := q (grid n j))) hq.intervalIntegrable
    (fun _ hx => hq hx.1)
  have hu := intervalIntegral.integral_mono_on (μ := volume) h
    hq.intervalIntegrable (intervalIntegrable_const (c := q (grid n (j+1))))
    (fun _ hx => hq hx.2)
  rw [intervalIntegral.integral_const, step, smul_eq_mul] at hl hu
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have aux (a : ℝ) : (n:ℝ) * (1 / n * a) = a := by field_simp
  unfold average
  exact ⟨(aux _).symm.trans_le (mul_le_mul_of_nonneg_left hl hpos.le),
    (mul_le_mul_of_nonneg_left hu hpos.le).trans_eq (aux _)⟩

theorem average_bound (hq : Monotone q) (hb : ∀ t, |q t| ≤ K) (hn : 0 < n) (j : ℕ) :
    |average q n j| ≤ K := by
  obtain ⟨hl,hu⟩ := average_mem hq hn j
  exact abs_le.mpr ⟨(abs_le.mp (hb _)).1.trans hl,hu.trans (abs_le.mp (hb _)).2⟩

theorem integrable_power (hq : Monotone q) (hb : ∀ t, |q t| ≤ K) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t => q t ^ k) volume a b := by
  rw [intervalIntegrable_iff]
  apply Measure.integrableOn_of_bounded (M := K^k) measure_Ioc_lt_top.ne
    (hq.measurable.pow_const k).aestronglyMeasurable
  refine .of_forall fun t => ?_
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb t) _

theorem local_error (hq : Monotone q) (hb : ∀ t, |q t| ≤ K) (hn : 0 < n) (k j : ℕ) :
    |(average q n j)^k / (n:ℝ) - ∫ t in grid n j..grid n (j+1), (q t)^k| ≤
      (q (grid n (j+1)) - q (grid n j)) * k * K^(k-1) * (1 / (n:ℝ)) := by
  have h := grid_le n j
  have aux : (average q n j)^k / (n:ℝ) =
      ∫ _t in grid n j..grid n (j+1), (average q n j)^k := by
    rw [intervalIntegral.integral_const, step, smul_eq_mul]
    ring
  rw [aux, ← intervalIntegral.integral_sub intervalIntegrable_const (integrable_power hq hb k _ _),
    ← Real.norm_eq_abs, ← step n j, ← abs_of_nonneg (sub_nonneg.mpr h)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Set.uIoc_of_le h] at ht
  rw [Real.norm_eq_abs]
  refine (abs_pow_sub_pow_le _ _ _).trans ?_
  have hd : |average q n j - q t| ≤ q (grid n (j+1)) - q (grid n j) := by
    obtain ⟨hl,hu⟩ := average_mem hq hn j
    exact abs_le.mpr ⟨by linarith [hq ht.2], by linarith [hq ht.1.le]⟩
  have hm := max_le (average_bound hq hb hn j) (hb t)
  have hn' := (abs_nonneg _).trans hd
  gcongr

theorem power_error (hq : Monotone q) (hb : ∀ t, |q t| ≤ K) (hn : 0 < n) (k : ℕ) :
    |(∑ i : Fin n, (average q n i.val)^k) / (n:ℝ) - ∫ t in (0:ℝ)..1, (q t)^k| ≤
      (q 1 - q 0) * k * K^(k-1) * (1 / (n:ℝ)) := by
  have h0 : grid n 0 = 0 := by simp [grid]
  have h1 : grid n n = 1 := by simp [grid,hn.ne']
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := grid n) (n := n)
    (fun _ _ => integrable_power hq hb k _ _)
  rw [h0,h1] at hsum
  rw [Fin.sum_univ_eq_sum_range (fun i => (average q n i)^k), Finset.sum_div,
    ← hsum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun i _ => local_error hq hb hn k i).trans
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_range_sub (fun j => q (grid n j)), h0,h1]

theorem tendsto_averages (hq : Monotone q) (hb : ∀ t, |q t| ≤ K) (k : ℕ) :
    Tendsto (fun m : ℕ => (∑ i : Fin (m+1), (average q (m+1) i.val)^k) / ((m+1:ℕ):ℝ))
      atTop (𝓝 (∫ t in (0:ℝ)..1, (q t)^k)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    ((q 1 - q 0) * k * K^(k-1))
  rw [mul_zero] at ht
  refine squeeze_zero (fun m => dist_nonneg) (fun m => ?_) ht
  rw [Real.dist_eq]
  simpa only [Nat.cast_succ,Nat.cast_add,Nat.cast_one] using power_error hq hb (Nat.succ_pos m) k

end SynchronousBinary.Tsirelson.Weighted.Horn
