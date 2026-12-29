import SynchronousBinary.Tsirelson.Threshold
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! §11.1 of the paper. Curved thresholds, the inverse grid and the
uniform Euler summation estimate (11.6). -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Threshold

def curve (U μ β u : ℝ) : ℝ := μ + (u-U) - β * (u-U)^2
def slope (U β u : ℝ) : ℝ := 1 - 2*β*(u-U)
def rad (μ β x : ℝ) : ℝ := Real.sqrt (1 - 4*β*(x-μ))
def invCurve (U μ β x : ℝ) : ℝ := U + (1-rad μ β x)/(2*β)
def bernoulli (t : ℝ) : ℝ := t^2-t+1/6

theorem curve_grid {a : ℝ} (ha : 0 < a) (U μ β δ : ℝ) {n : ℕ} (k : Fin n) :
    grid a (a * (curve U μ β 0 - 1)) (curve U μ β δ - curve U μ β 0)
      (-2*a*β*δ^2) k = curve U μ β ((k.val+1 : ℝ)*δ) := by
  unfold grid curve
  field_simp
  ring

theorem curve_strictMono {U μ β : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1/32) :
    StrictMonoOn (curve U μ β) (Set.Iic (U+6)) := by
  intro u hu v hv huv
  change u ≤ U + 6 at hu
  change v ≤ U + 6 at hv
  have h : 0 < 1 - β*(v+u-2*U) := by
    nlinarith [mul_le_mul_of_nonneg_left (show v+u-2*U ≤ 12 by linarith) hb]
  unfold curve
  nlinarith [mul_pos (sub_pos.mpr huv) h]

theorem grid_monotone {a U μ β δ : ℝ} (ha : 0 < a) (hb : 0 ≤ β) (hb' : β ≤ 1/32)
    (hd : 0 < δ) {n : ℕ} (hn : n * δ ≤ U + 6) :
    Monotone (grid (n := n) a (a * (curve U μ β 0 - 1)) (curve U μ β δ - curve U μ β 0)
      (-2*a*β*δ^2)) := by
  have hi (k : Fin n) : (k.val+1 : ℝ)*δ ∈ Set.Iic (U+6) :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt : (k.val+1 : ℝ) ≤ n) hd.le) hn
  intro i j hij
  rw [curve_grid ha, curve_grid ha]
  apply (curve_strictMono hb hb').monotoneOn (hi i) (hi j)
  exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hij) _) hd.le

theorem curve_inverse {U μ β x : ℝ} (hu : 2 ≤ U) (hm : 0 ≤ μ) (hm' : μ ≤ 1)
    (hb : 0 < β) (hb' : β ≤ 1/32) (hx : 0 ≤ x) (hx' : x ≤ 4) :
    curve U μ β (invCurve U μ β x) = x ∧
      slope U β (invCurve U μ β x) = rad μ β x ∧ invCurve U μ β x ∈ Set.Icc 0 (U+6) := by
  have disc : 1/2 ≤ 1 - 4*β*(x-μ) := by
    nlinarith [mul_le_mul_of_nonneg_left (show x-μ ≤ 4 by linarith) hb.le]
  have hr : rad μ β x ^ 2 = 1 - 4*β*(x-μ) :=
    Real.sq_sqrt (by linarith)
  have hr' : 1/2 ≤ rad μ β x := by
    have hp : 0 ≤ rad μ β x := Real.sqrt_nonneg _
    nlinarith
  have h : (invCurve U μ β x - U) * (1 + rad μ β x) = 2*(x-μ) := by
    unfold invCurve
    field_simp
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold curve invCurve
    field_simp
    nlinarith
  · unfold slope invCurve
    field_simp
    ring
  · by_contra! hn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg
      (show invCurve U μ β x - U + 2 ≤ 0 by linarith) (show 0 ≤ 1 + rad μ β x by linarith)]
  · by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ invCurve U μ β x - U - 6 by linarith)
      (show 0 ≤ 1 + rad μ β x by linarith)]

theorem curve_taylor (U μ β y u : ℝ) :
    curve U μ β y - curve U μ β u = slope U β y * (y-u) + β * (y-u)^2 := by
  unfold curve slope
  ring

private theorem quadratic_sum (m : ℕ) (r β y δ : ℝ) :
    (∑ k ∈ Finset.range m, (r * (y - (k+1 : ℝ)*δ) + β * (y - (k+1 : ℝ)*δ)^2)) =
      r * (m*y - δ*m*(m+1)/2) +
      β * (m*y^2 - δ*y*m*(m+1) + δ^2*m*(m+1)*(2*m+1)/6) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem curve_cut_sum {U μ β δ y : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1/32)
    (hd : 0 < δ) (hy : y ∈ Set.Icc 0 (U+6)) {n : ℕ}
    (hn : ⌊y/δ⌋₊ ≤ n) (hn' : n * δ ≤ U + 6) :
    (∑ k ∈ Finset.range n, (curve U μ β y - curve U μ β ((k+1:ℝ)*δ))⁺) =
      ∑ k ∈ Finset.range ⌊y/δ⌋₊, (slope U β y * (y - (k+1:ℝ)*δ) + β * (y - (k+1:ℝ)*δ)^2) := by
  have mono : MonotoneOn (curve U μ β) (Set.Iic (U+6)) := (curve_strictMono hb hb').monotoneOn
  rw [← Finset.sum_range_add_sum_Ico _ hn]
  have hzero : (∑ k ∈ Finset.Ico ⌊y/δ⌋₊ n, (curve U μ β y - curve U μ β ((k+1:ℝ)*δ))⁺) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
    have h3 : (k+1:ℝ)*δ ≤ U+6 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h2 : (k+1 : ℝ) ≤ n) hd.le).trans hn'
    have h4 : y < (k+1:ℝ)*δ := by
      rw [← div_lt_iff₀ hd, ← Nat.cast_succ]
      exact Nat.lt_of_floor_lt (Nat.lt_succ_of_le h1)
    exact posPart_eq_zero.mpr (sub_nonpos.mpr (mono hy.2 h3 h4.le))
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 := Finset.mem_range.mp hk
  have h2 : (k+1:ℝ)*δ ≤ y := by
    rw [← le_div_iff₀ hd, ← Nat.cast_succ]
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (div_nonneg hy.1 hd.le))
  rw [posPart_eq_self.mpr (sub_nonneg.mpr (mono (h2.trans hy.2) hy.2 h2)), curve_taylor]


private theorem curve_integral (U μ β y : ℝ) :
    (∫ u in (0:ℝ)..y, (curve U μ β y - curve U μ β u)) =
      slope U β y * y^2/2 + β*y^3/3 := by
  let F : ℝ → ℝ := fun u => -(slope U β y / 2) * (y-u)^2 - (β/3) * (y-u)^3
  have hd (u : ℝ) : HasDerivAt F (curve U μ β y - curve U μ β u) u := by
    have hp := (hasDerivAt_const u y).sub (hasDerivAt_id' u)
    rw [curve_taylor]
    convert (((hp.pow 2).const_mul (-(slope U β y / 2))).sub ((hp.pow 3).const_mul (β/3))) using 1
    all_goals first | rfl | (simp only [Pi.sub_apply]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((show Continuous (fun u => curve U μ β y - curve U μ β u) by unfold curve; fun_prop).intervalIntegrable _ _)]
  unfold F
  ring

/-- Exact residual behind (11.6), before inserting the inverse branch. -/
theorem euler_identity {U μ β δ y : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1/32) (hd : 0 < δ)
    (hy : y ∈ Set.Icc 0 (U+6)) {n : ℕ} (hn : ⌊y/δ⌋₊ ≤ n) (hn' : n * δ ≤ U + 6) :
    let t := Int.fract (y/δ)
    δ * (∑ k ∈ Finset.range n, (curve U μ β y - curve U μ β ((k+1:ℝ)*δ))⁺) =
      (∫ u in (0:ℝ)..y, (curve U μ β y - curve U μ β u))
        - δ/2 * (curve U μ β y - curve U μ β 0) + δ^2/12 * slope U β 0
        - δ^2/2 * slope U β y * bernoulli t
        - β * δ^3 / 6 * t * (2*t-1) * (t-1) := by
  intro t
  have het : (⌊y/δ⌋₊ : ℝ) = y/δ - t := by
    rw [natCast_floor_eq_intCast_floor (div_nonneg hy.1 hd.le)]
    unfold t Int.fract
    ring
  have hs : slope U β 0 = slope U β y + 2*β*y := by unfold slope; ring
  rw [curve_cut_sum hb hb' hd hy hn hn', quadratic_sum, curve_integral, curve_taylor, hs, het]
  unfold bernoulli
  field_simp
  ring

/-- Formula (11.6) with a uniform, explicit bound valid for every δ > 0.
The mesh may pass exactly through an eigenvalue. -/
theorem euler_uniform {U μ β δ x : ℝ} (hu : 2 ≤ U) (hm : 0 ≤ μ) (hm' : μ ≤ 1)
    (hb : 0 < β) (hb' : β ≤ 1/32) (hd : 0 < δ) (hx : 0 ≤ x) (hx' : x ≤ 4) :
    let y := invCurve U μ β x
    let n := ⌊(U+6)/δ⌋₊
    |δ * (∑ k ∈ Finset.range n, (x - curve U μ β ((k+1:ℝ)*δ))⁺) -
      ((∫ u in (0:ℝ)..y, (x - curve U μ β u)) - δ/2 * (x - curve U μ β 0)
       + δ^2/12 * slope U β 0 - δ^2/2 * rad μ β x * bernoulli (Int.fract (y/δ)))| ≤ β * δ^3 / 6 := by
  intro y n
  obtain ⟨he, hs, hy⟩ := curve_inverse hu hm hm' hb hb' hx hx'
  have hn : ⌊y/δ⌋₊ ≤ n := Nat.floor_mono (div_le_div_of_nonneg_right hy.2 hd.le)
  have hn' : (n:ℝ)*δ ≤ U+6 :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (by linarith) hd.le))
  have hi := euler_identity (μ := μ) hb.le hb' hd hy hn hn'
  dsimp only at hi
  rw [he, hs] at hi
  rw [hi, sub_right_comm, sub_self, zero_sub, abs_neg]
  let t := Int.fract (y/δ)
  have ht : 0 ≤ t := Int.fract_nonneg _
  have ht' : t < 1 := Int.fract_lt_one _
  have bound (z a c : ℝ) (hzc : |z| ≤ c) (ha : |a| ≤ 1) : |z*a| ≤ c := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg z) ha).trans hzc
  apply bound _ _ _ _ (show |t-1| ≤ 1 from abs_le.mpr (by constructor <;> linarith))
  apply bound _ _ _ _ (show |2*t-1| ≤ 1 from abs_le.mpr (by constructor <;> linarith))
  apply bound _ _ _ _ (show |t| ≤ 1 by rw [abs_of_nonneg ht]; exact ht'.le)
  exact le_of_eq (abs_of_nonneg (by positivity))

end SynchronousBinary.Tsirelson.Threshold
