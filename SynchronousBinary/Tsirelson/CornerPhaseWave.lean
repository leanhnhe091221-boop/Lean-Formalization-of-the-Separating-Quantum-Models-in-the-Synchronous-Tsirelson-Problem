import SynchronousBinary.Tsirelson.CornerPhaseGrid
import SynchronousBinary.Tsirelson.CornerPhase

/-! The actual oscillatory term of (11.8), its uniform Lipschitz bound,
and the scalar estimate for (12.5), including variation of the prefactor.
The error is quadratic in the velocity and applies to unbounded sequences
of velocities with bounded trace two-norm. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open Threshold Filter MatrixAnalysis
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

def cornerWave (U μ β κ δ x : ℝ) : ℝ :=
  κ * δ^2 / 2 * rad μ β x * bern (invCurve U μ β x / δ)

def clippedWave (U μ β κ δ x : ℝ) : ℝ := cornerWave U μ β κ δ (max (min x 4) 0)

def waveError (ρ κ δ η : ℝ) : ℝ := 100 * (1+ρ^2) * (κ+δ+η)

variable {U μ β κ δ x y s ρ η : ℝ}

theorem wave_lipschitz (hm : μ ∈ Set.Icc (0:ℝ) 1) (hb : β ∈ Set.Ioc (0:ℝ) (1/32))
    (hk : 0 < κ) (hd : δ ∈ Set.Ioc (0:ℝ) 1)
    (hx : x ∈ Set.Icc (0:ℝ) 4) (hy : y ∈ Set.Icc (0:ℝ) 4) :
    |cornerWave U μ β κ δ x - cornerWave U μ β κ δ y| ≤ 3*(κ*δ)*|x-y| := by
  obtain ⟨dr,di,_⟩ := grid_bounds U hm hb hx hy
  have ry := (rad_bounds hm hb hy).1
  have hd0 := hd.1
  let b := fun z => bern (invCurve U μ β z / δ)
  have db : |b x - b y| ≤ 2*|x-y|/δ := by
    apply (bern_lipschitz _ _).trans
    rw [← sub_div,abs_div,abs_of_pos hd0]
    exact div_le_div_of_nonneg_right di hd0.le
  have he : cornerWave U μ β κ δ x - cornerWave U μ β κ δ y =
      κ*δ^2/2 * ((rad μ β x - rad μ β y)*b x + rad μ β y*(b x - b y)) := by
    unfold cornerWave b
    ring
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < κ*δ^2/2)]
  have h1 := mul_le_mul dr (bern_bound (invCurve U μ β x / δ)) (abs_nonneg _) (abs_nonneg _)
  have h2 := mul_le_mul (show |rad μ β y| ≤ 2 from abs_le.mpr ⟨by linarith [ry.1],ry.2⟩)
    db (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  have e : |(rad μ β x - rad μ β y)*b x + rad μ β y*(b x - b y)| ≤
      |x-y| * 1 + 2 * (2*|x-y|/δ) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add h1 h2
  apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ κ*δ^2/2)).trans
  calc
    _ = κ*δ*|x-y| * (δ+4)/2 := by field_simp; ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (show δ+4 ≤ 6 by linarith [hd.2])
        (by positivity : 0 ≤ κ*δ*|x-y|)
      linarith

theorem clippedWave_eq (hx : x ∈ Set.Icc (0:ℝ) 4) :
    clippedWave U μ β κ δ x = cornerWave U μ β κ δ x := by
  rw [clippedWave,min_eq_left hx.2,max_eq_left hx.1]

theorem clippedWave_lipschitz (hm : μ ∈ Set.Icc (0:ℝ) 1)
    (hb : β ∈ Set.Ioc (0:ℝ) (1/32)) (hk : 0 < κ) (hd : δ ∈ Set.Ioc (0:ℝ) 1) (x y : ℝ) :
    |clippedWave U μ β κ δ x - clippedWave U μ β κ δ y| ≤ 3*(κ*δ)*|x-y| := by
  have mem (v : ℝ) : max (min v 4) 0 ∈ Set.Icc (0:ℝ) 4 :=
    ⟨le_max_right _ _,max_le (min_le_right _ _) (by norm_num)⟩
  have hd0 := hd.1
  apply (wave_lipschitz hm hb hk hd (mem x) (mem y)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_max_sub_max_le_abs _ _ _).trans
  exact (abs_min_sub_min_le_max x 4 y 4).trans (by simp)

theorem waveError_tendsto {ι : Type*} {l : Filter ι} (ρ : ℝ) {k d e : ι → ℝ}
    (hk : Tendsto k l (𝓝 0)) (hd : Tendsto d l (𝓝 0)) (he : Tendsto e l (𝓝 0)) :
    Tendsto (fun i => waveError ρ (k i) (d i) (e i)) l (𝓝 0) := by
  simpa [waveError] using ((hk.add hd).add he).const_mul (100*(1+ρ^2))

private theorem phase_bern (u v : ℝ) (n : ℤ) :
    |bern u - 1/6 + (|v|)| ≤ |u - n - v| + v^2 := by
  have h := bern_lipschitz (u-n) v
  have he : bern (u-n) = bern u := by
    simpa only [sub_add_cancel] using (bern_period (u-n) n).symm
  rw [he] at h
  have hv := bern_remainder v
  rw [abs_le] at h ⊢
  constructor <;> linarith [sq_nonneg v]

private theorem phase_error (hm : μ ∈ Set.Icc (0:ℝ) 1)
    (hb : β ∈ Set.Ioc (0:ℝ) (1/32)) (hk : 0 < κ) (hd : δ ∈ Set.Ioc (0:ℝ) 1)
    (hl : s ∈ Set.Icc (0:ℝ) 4) (hx : s+κ*δ*x ∈ Set.Icc (0:ℝ) 4)
    (hphase : ∃ n : ℤ, |invCurve U μ β s / δ - n - κ / rad μ β s * ρ| ≤ κ*η) :
    |rad μ β (s+κ*δ*x) * bern (invCurve U μ β (s+κ*δ*x) / δ) - rad μ β s / 6 +
      κ * (|x+ρ|)| ≤ κ * waveError ρ κ δ η * (1+x^2) := by
  obtain ⟨n,hn⟩ := hphase
  have he : 0 ≤ η := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hn) hk
  have hd0 := hd.1
  let r := rad μ β s
  let u := invCurve U μ β (s+κ*δ*x) / δ
  let v := κ / r * (x+ρ)
  let D := (1+ρ^2)*(1+x^2)
  have d1 : 1 ≤ D := by dsimp [D]; nlinarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg x)]
  have d2 : x^2 + ρ^2 ≤ D := by dsimp [D]; nlinarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg x)]
  have d3 : |x| ≤ D := by
    have dx : 1+x^2 ≤ D := le_mul_of_one_le_left (by positivity) (by nlinarith [sq_nonneg ρ])
    exact le_trans (by nlinarith [sq_abs x,sq_nonneg (|x|-1)]) dx
  have hr : 1/2 ≤ r := (rad_bounds hm hb hl).1.1
  have hr' : r ≤ 2 := (rad_bounds hm hb hl).1.2
  have hr0 : 0 < r := by linarith
  obtain ⟨dr,_,dy⟩ := grid_bounds U hm hb hx hl
  rw [add_sub_cancel_left] at dr dy
  have du : |u - n - v| ≤ κ*η + 2*κ^2*D := by
    have eq : u - n - v = (invCurve U μ β s / δ - n - κ / r * ρ) +
        ((invCurve U μ β (s+κ*δ*x) - invCurve U μ β s) - (κ*δ*x)/r)/δ := by
      dsimp [u,v]
      field_simp
      ring
    rw [eq]
    apply (abs_add_le _ _).trans
    apply add_le_add hn
    rw [abs_div,abs_of_pos hd0]
    apply (div_le_div_of_nonneg_right dy hd0.le).trans
    calc
      _ = 2*κ^2*(δ*x^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (sq_nonneg x) hd.2).trans (by nlinarith [sq_nonneg ρ]))
        (by positivity)
  have dv : v^2 ≤ 8*κ^2*D := by
    have e : κ/r ≤ 2*κ := (div_le_iff₀ hr0).mpr (by nlinarith)
    rw [show v^2 = (κ/r)^2*(x+ρ)^2 from mul_pow _ _ _]
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) e 2)
      (show (x+ρ)^2 ≤ 2*D by nlinarith [sq_nonneg (x-ρ)]) (sq_nonneg _) (sq_nonneg _)).trans_eq
    ring
  have pref : |(rad μ β (s+κ*δ*x) - r)*bern u| ≤ κ*δ*D := by
    rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (bern_bound u)).trans
    apply dr.trans
    rw [abs_mul,abs_of_pos (by positivity : 0 < κ*δ)]
    exact mul_le_mul_of_nonneg_left d3 (by positivity)
  have scale : r * |v| = κ * |x+ρ| := by
    rw [show v = κ/r*(x+ρ) from rfl,abs_mul,abs_of_pos (by positivity : 0 < κ/r),
      ← mul_assoc,mul_div_cancel₀ _ hr0.ne']
  have eq : rad μ β (s+κ*δ*x) * bern u - r / 6 + κ * |x+ρ| =
      (rad μ β (s+κ*δ*x) - r) * bern u + r * (bern u - 1/6 + |v|) := by
    rw [← scale]; ring
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul r,abs_of_pos hr0]
  have db := (phase_bern u v n).trans (add_le_add du dv)
  apply (add_le_add pref (mul_le_mul hr' db (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2))).trans
  have he' := le_mul_of_one_le_right (show 0 ≤ κ*η by positivity) d1
  have hright : κ * waveError ρ κ δ η * (1+x^2) = 100*κ*(κ+δ+η)*D := by
    unfold waveError D
    ring
  rw [hright]
  have hD := d1.trans' zero_le_one
  linarith [show 0 ≤ κ^2*D by positivity,show 0 ≤ κ*δ*D by positivity,
    show 0 ≤ κ*η*D by positivity]

theorem wave_corner (hm : μ ∈ Set.Icc (0:ℝ) 1) (hb : β ∈ Set.Ioc (0:ℝ) (1/32))
    (hk : 0 < κ) (hd : δ ∈ Set.Ioc (0:ℝ) 1) (hl : s ∈ Set.Icc (0:ℝ) 4)
    (hx : s+κ*δ*x ∈ Set.Icc (0:ℝ) 4)
    (hphase : ∃ n : ℤ, |invCurve U μ β s / δ - n - κ / rad μ β s * ρ| ≤ κ*η) :
    |(cornerWave U μ β κ δ (s+κ*δ*x) - cornerWave U μ β κ δ s)/(κ*δ)^2 +
      (|x+ρ|-|ρ|)/2| ≤ waveError ρ κ δ η * (1+x^2) := by
  have h1 := phase_error hm hb hk hd hl hx hphase
  have h0 := phase_error (x:=0) hm hb hk hd hl (by simpa using hl) hphase
  simp only [mul_zero,add_zero,zero_add,zero_pow (by decide : (2:ℕ) ≠ 0),mul_one] at h0
  have hn : 0 ≤ κ * waveError ρ κ δ η := (abs_nonneg _).trans h0
  have h := (abs_sub _ _).trans (add_le_add h1 h0)
  have hd0 := hd.1
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*κ)
  rw [← abs_of_pos (by positivity : 0 < 2*κ),← abs_mul]
  apply le_trans (le_of_eq _) (le_trans h _)
  · apply congrArg abs
    unfold cornerWave
    field_simp
    ring
  · rw [abs_of_pos (by positivity : 0 < 2*κ)]
    nlinarith [mul_nonneg hn (sq_nonneg x)]

theorem clippedWave_continuous (U : ℝ) (hm : μ ∈ Set.Icc (0:ℝ) 1)
    (hb : β ∈ Set.Ioc (0:ℝ) (1/32)) (hk : 0 < κ) (hd : δ ∈ Set.Ioc (0:ℝ) 1) :
    Continuous (clippedWave U μ β κ δ) := by
  have hd0 := hd.1
  have h : LipschitzWith ⟨3*(κ*δ),by positivity⟩ (clippedWave U μ β κ δ) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    exact clippedWave_lipschitz hm hb hk hd x y
  exact h.continuous

theorem clippedWave_corner (hm : μ ∈ Set.Icc (0:ℝ) 1) (hb : β ∈ Set.Ioc (0:ℝ) (1/32))
    (hk : 0 < κ) (hd : δ ∈ Set.Ioc (0:ℝ) 1) (hl : s ∈ Set.Icc (0:ℝ) 4)
    (hx : s+κ*δ*x ∈ Set.Icc (0:ℝ) 4)
    (hphase : ∃ n : ℤ, |invCurve U μ β s / δ - n - κ / rad μ β s * ρ| ≤ κ*η) :
    |(clippedWave U μ β κ δ (s+κ*δ*x) - clippedWave U μ β κ δ s)/(κ*δ)^2 +
      (|x+ρ|-|ρ|)/2| ≤ waveError ρ κ δ η * (1+x^2) := by
  rw [clippedWave_eq hx,clippedWave_eq hl]
  exact wave_corner hm hb hk hd hl hx hphase

end SynchronousBinary.Tsirelson.Response
