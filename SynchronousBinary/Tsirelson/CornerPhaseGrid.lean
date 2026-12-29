import SynchronousBinary.Tsirelson.ResponseCorner
import SynchronousBinary.Tsirelson.ThresholdCurve

/-! Scalar estimates on the curved grid of §§11.1 and 12.2. The
Lipschitz bounds are uniform in the displacement U of the grid. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open Threshold
set_option maxHeartbeats 1100000

theorem bern_bound (x : ℝ) : |bern x| ≤ 1 := by
  have h := Int.fract_nonneg x
  have h' := Int.fract_lt_one x
  unfold bern
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (Int.fract x - 1/2)]

private theorem bern_le {x y : ℝ} (h : x ≤ y) : |bern x - bern y| ≤ y-x := by
  have hx := Int.fract_nonneg x
  have hx' := Int.fract_lt_one x
  have hy := Int.fract_nonneg y
  have hy' := Int.fract_lt_one y
  have he : y-x = Int.fract y-Int.fract x + (⌊y⌋ - ⌊x⌋ : ℝ) := by
    simp only [Int.fract]; ring
  rcases (Int.floor_mono h).eq_or_lt with hq|hq
  · have hd : Int.fract y-Int.fract x = y-x := by simpa [hq] using he.symm
    have eq : bern x - bern y = (y-x)*(1-Int.fract x-Int.fract y) := by
      rw [← hd]
      unfold bern
      ring
    rw [eq,abs_mul,abs_of_nonneg (sub_nonneg.mpr h)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr h) (abs_le.mpr ⟨by linarith,by linarith⟩)
  · have hg : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast (Int.add_one_le_iff.mpr hq)
    apply (abs_sub_le _ (1/6) _).trans
    have h1 : |bern x - 1/6| ≤ 1-Int.fract x := by
      rw [abs_le,bern]
      constructor <;> nlinarith [sq_nonneg (1-Int.fract x)]
    have h2 : |1/6 - bern y| ≤ Int.fract y := by
      rw [abs_le,bern]
      constructor <;> nlinarith
    linarith

theorem bern_lipschitz (x y : ℝ) : |bern x - bern y| ≤ |x-y| := by
  rcases le_total x y with h|h
  · rw [abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr h)]
    exact bern_le h
  · rw [abs_sub_comm (bern x),abs_of_nonneg (sub_nonneg.mpr h)]
    exact bern_le h

variable {U μ β κ δ x y : ℝ}

theorem rad_bounds (hm : μ ∈ Set.Icc (0:ℝ) 1) (hb : β ∈ Set.Ioc (0:ℝ) (1/32))
    (hx : x ∈ Set.Icc (0:ℝ) 4) :
    rad μ β x ∈ Set.Icc (1/2:ℝ) 2 ∧ rad μ β x ^ 2 = 1-4*β*(x-μ) := by
  have h1 := mul_le_mul_of_nonneg_left (show x-μ ≤ 4 by linarith [hx.2,hm.1]) hb.1.le
  have h2 := mul_le_mul_of_nonneg_left (show -1 ≤ x-μ by linarith [hx.1,hm.2]) hb.1.le
  have hs : rad μ β x ^ 2 = 1-4*β*(x-μ) := Real.sq_sqrt (by nlinarith [hb.2])
  have h0 : 0 ≤ rad μ β x := Real.sqrt_nonneg _
  exact ⟨⟨by nlinarith [hb.2],by nlinarith [hb.2]⟩,hs⟩

theorem grid_bounds (U : ℝ) (hm : μ ∈ Set.Icc (0:ℝ) 1)
    (hb : β ∈ Set.Ioc (0:ℝ) (1/32)) (hx : x ∈ Set.Icc (0:ℝ) 4)
    (hy : y ∈ Set.Icc (0:ℝ) 4) :
    |rad μ β x - rad μ β y| ≤ |x-y| ∧
    |invCurve U μ β x - invCurve U μ β y| ≤ 2*|x-y| ∧
    |(invCurve U μ β x - invCurve U μ β y) - (x-y)/rad μ β y| ≤ 2*(x-y)^2 := by
  obtain ⟨rx,ex⟩ := rad_bounds hm hb hx
  obtain ⟨ry,ey⟩ := rad_bounds hm hb hy
  let r := rad μ β x
  let s := rad μ β y
  have ep : 1 ≤ r+s := by dsimp [r,s]; linarith [rx.1,ry.1]
  have hp : 0 < r+s := by linarith
  have hs : 0 < s := by dsimp [s]; linarith [ry.1]
  have hb0 := hb.1
  have e : (s-r)*(r+s) = 4*β*(x-y) := by dsimp [s,r]; nlinarith
  have dr : |s-r| ≤ |x-y| := by
    apply le_trans (le_mul_of_one_le_right (abs_nonneg _) ep)
    rw [← abs_of_pos hp,← abs_mul,e,abs_mul,abs_of_pos (by positivity : 0 < 4*β)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hb.2])
  have ei : invCurve U μ β x - invCurve U μ β y = 2*(x-y)/(r+s) := by
    apply (eq_div_iff hp.ne').mpr
    have eu : invCurve U μ β x - invCurve U μ β y = (s-r)/(2*β) := by
      unfold invCurve s r; ring
    rw [eu,div_mul_eq_mul_div,e]
    field_simp
    ring
  refine ⟨by rw [abs_sub_comm]; exact dr,?_,?_⟩
  · rw [ei,abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_self (by positivity) ep
  · have ed : 2*(x-y)/(r+s) - (x-y)/s = (s-r)*(x-y)/((r+s)*s) := by field_simp; ring
    rw [ei,ed,abs_div,abs_mul,abs_of_pos (mul_pos hp hs)]
    apply (div_le_iff₀ (mul_pos hp hs)).mpr
    have hh : 1/2 ≤ (r+s)*s := le_trans ry.1 (le_mul_of_one_le_left hs.le ep)
    exact (mul_le_mul_of_nonneg_right dr (abs_nonneg _)).trans (by
      rw [← sq,sq_abs]
      nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (x-y))])

end SynchronousBinary.Tsirelson.Response
