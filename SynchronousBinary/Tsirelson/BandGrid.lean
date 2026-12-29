import SynchronousBinary.Tsirelson.BandHull

/-! Recover a simultaneous positive-part maximum on a countable grid.
Every midpoint deficit is nonnegative, and the quadratic moment bounds
their total. No diagonal choice over uncountably many variables is used. -/

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Band
open MatrixAnalysis Six Filter Topology MeasureTheory
open scoped ComplexOrder CStarAlgebra

def width (n : ℕ) := 4 / ((n:ℝ)+1)

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

theorem width_spec (n : ℕ) : ((n:ℝ)+1)*width n = 4 :=
  mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)

def node (n j : ℕ) : Interval :=
  ⟨min 4 (midpoint (width n) j),le_min (by norm_num) (by
    have := width_pos n
    unfold midpoint
    positivity),min_le_left _ _⟩

theorem node_eq {n j : ℕ} (h : j ∈ Finset.range (n+1)) :
    (node n j : ℝ) = midpoint (width n) j := by
  apply min_eq_right
  have hj : (j:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp h)
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith : (j:ℝ)+1/2 ≤ n+1)
    (width_pos n).le) (width_spec n).le

theorem node_near (n : ℕ) (y : Interval) :
    ∃ j ∈ Finset.range (n+1), |(node n j : ℝ) - y| ≤ width n := by
  let j := min n ⌊(y:ℝ) / width n⌋₊
  have hj : j ∈ Finset.range (n+1) := Finset.mem_range.mpr
    (Nat.lt_succ_of_le (min_le_left _ _))
  have hw := width_pos n
  have lo : (j:ℝ) * width n ≤ y :=
    (le_div_iff₀ hw).mp (le_trans (Nat.cast_le.mpr (min_le_right _ _))
      (Nat.floor_le (div_nonneg y.property.1 hw.le)))
  have hi : (y:ℝ) ≤ ((j:ℝ)+1) * width n := by
    unfold j
    rcases le_total n ⌊(y:ℝ)/width n⌋₊ with h|h
    · rw [min_eq_left h,width_spec]
      exact y.property.2
    · rw [min_eq_right h]
      exact ((div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)).le
  refine ⟨j,hj,?_⟩
  rw [node_eq hj,midpoint,abs_le]
  constructor <;> linarith

private theorem integral_error (z : System) {f : Interval → ℝ} (hf : Continuous f)
    (r : ℝ) (h : ∀ x, |f x| ≤ r) : |∫ x, f x ∂law z| ≤ r := by
  have hi : Integrable f (law z) := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  exact abs_integral_le_integral_abs.trans ((integral_mono hi.abs
    (integrable_const r) h).trans (by simp))

theorem calls_lipschitz (z : System) (x y : Interval) :
    |calls (law z) x - calls (law z) y| ≤ |(x:ℝ)-y| := by
  have hi (u : Interval) : Integrable (hinge u) (law z) :=
    (hinge_continuous _).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [calls,calls,← integral_sub (hi x) (hi y)]
  apply integral_error z ((hinge_continuous _).sub (hinge_continuous _))
  intro t
  have h₁ := le_max_left ((t:ℝ) - x) 0
  have h₂ := le_max_right ((t:ℝ) - x) 0
  have h₃ := le_max_left ((t:ℝ) - y) 0
  have h₄ := le_max_right ((t:ℝ) - y) 0
  have h₅ := le_abs_self ((x:ℝ)-y)
  have h₆ := neg_le_abs ((x:ℝ)-y)
  simp only [Pi.sub_apply,hinge]
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    apply max_le <;> linarith
  · rw [sub_le_iff_le_add]
    apply max_le <;> linarith

theorem value_lipschitz {m : Data} (hm : m ∈ enlarged) (x y : Interval) :
    |value x m - value y m| ≤ |(x:ℝ)-y| := by
  apply enlarged_bound (f := value x - value y) _ hm
  rintro p ⟨_,z,_,_,h⟩
  change |value x p - value y p| ≤ _
  rw [h,h]
  exact calls_lipschitz z _ _

theorem grid_accuracy (z : System) (n : ℕ) :
    |(z.2.trace (sumOp z ^ 2)).re -
      2 * width n * ∑ j ∈ Finset.range (n+1), calls (law z) (node n j)| ≤ width n ^ 2 := by
  let f (j : ℕ) := hinge (node n j)
  have hc (j : ℕ) : Continuous (f j) := hinge_continuous _
  have hsum := continuous_finsetSum (Finset.range (n+1)) (fun j _ => hc j)
  have he := integral_error z (f := fun x : Interval => (x:ℝ)^2 -
    2 * width n * (∑ j ∈ Finset.range (n+1), f j x))
    ((continuous_subtype_val.pow 2).sub (continuous_const.mul hsum)) (width n ^ 2) (by
      intro x
      have heq : (∑ j ∈ Finset.range (n+1), f j x) =
          ∑ j ∈ Finset.range (n+1), max ((x:ℝ) - midpoint (width n) j) 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        unfold f hinge
        rw [node_eq hj]
      rw [heq]
      exact midpoint_quadrature _ (width_pos n) (n+1) _ x.property.1
        (by push_cast; rw [width_spec]; exact x.property.2))
  have h₁ : Integrable (fun x : Interval => (x:ℝ)^2) (law z) :=
    (continuous_subtype_val.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable (fun x : Interval => 2*width n *
      (∑ j ∈ Finset.range (n+1), f j x)) (law z) :=
    (continuous_const.mul hsum).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_sub h₁ h₂,integral_const_mul,
    integral_finsetSum _ (fun j _ => (hc j).integrable_of_hasCompactSupport
      (.of_compactSpace _)),law_power] at he
  exact he

theorem grid_accuracy_enlarged {m : Data} (hm : m ∈ enlarged) (n : ℕ) :
    |second m - 2 * width n * ∑ j ∈ Finset.range (n+1), value (node n j) m| ≤ width n ^ 2 := by
  let f := second - (2 * width n) • (∑ j ∈ Finset.range (n+1), value (node n j))
  have he (p : Data) : f p =
      second p - 2 * width n * ∑ j ∈ Finset.range (n+1), value (node n j) p := by
    simp only [f,sub_apply,smul_apply,sum_apply,smul_eq_mul]
  rw [← he]
  apply enlarged_bound _ hm
  rintro p ⟨_,z,_,hp,hv⟩
  rw [he,second_eq p z hp]
  simp_rw [hv]
  exact grid_accuracy z n

/-- All deficits are nonnegative on the grid. The total deficit is small
because both quadratures use the same second moment. -/
theorem simultaneous_maximum {m : Data} (hm : m ∈ enlarged) (z : System) (he : central m = z.1)
    (hcut : ∀ n j, value (node n j) m ≤ calls (law z) (node n j)) (y : Interval) :
    value y m = calls (law z) y := by
  have hnear (n : ℕ) : |value y m - calls (law z) y| ≤ 3*width n := by
    obtain ⟨j,hj,hjy⟩ := node_near n y
    have ha := grid_accuracy z n
    have hb := grid_accuracy_enlarged hm n
    rw [second_eq m z he] at hb
    have hbound : (∑ i ∈ Finset.range (n+1), (calls (law z) (node n i) -
        value (node n i) m)) ≤ width n := by
      apply le_of_mul_le_mul_left _ (show 0 < 2 * width n from mul_pos (by norm_num) (width_pos n))
      rw [Finset.sum_sub_distrib]
      linarith [(abs_le.mp ha).1,(abs_le.mp hb).2]
    have hdef := (Finset.single_le_sum (f := fun i => calls (law z) (node n i) -
      value (node n i) m) (fun i _ => sub_nonneg.mpr (hcut n i)) hj).trans hbound
    have hv := abs_le.mp ((value_lipschitz hm (node n j) y).trans hjy)
    have hg := abs_le.mp ((calls_lipschitz z (node n j) y).trans hjy)
    rw [abs_le]
    constructor <;> linarith [hcut n j,hv.1,hv.2,hg.1,hg.2,width_pos n]
  have ht : Tendsto (fun n => 3*width n) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 12
    rw [mul_zero] at h
    refine h.congr' (.of_forall fun n => ?_)
    unfold width
    ring
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto ht (.of_forall hnear)))

end SynchronousBinary.Tsirelson.Band
