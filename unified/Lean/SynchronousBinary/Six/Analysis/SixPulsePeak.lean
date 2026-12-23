import SynchronousBinary.Six.Analysis.SixPulseBounds

/-! A shared root can be chosen by maximizing only over the common pulse
segment: every still label-dependent scalar level is strictly lower. This
avoids imposing a particular holonomy or choosing a winning PVM projection. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Six.Word
open Polynomial Finset
open scoped Polynomial Classical

namespace AlgebraicWord
variable {m N : ℕ} (W : AlgebraicWord m N)
lemma near_one (hm : 2≤m) : W.α-1<1/100 ∧ W.gamma^7≤101/100 := by
  have m2 : (2:ℝ)≤m := by exact_mod_cast hm
  have mp : 0<(m:ℝ) := by linarith
  have huge : (100:ℝ)<m^112 := lt_of_lt_of_le (by norm_num : (100:ℝ)<2^112) (pow_le_pow_left₀ (by norm_num) m2 _)
  have small := W.small_step; push_cast at small
  have eq : (m:ℝ)^120=(m:ℝ)^8*m^112 := by ring
  rw [eq,mul_assoc] at small
  have mulsmall : (m:ℝ)^112*(W.α-1)<1 := (mul_lt_mul_iff_right₀ (pow_pos mp 8)).mp (show (m:ℝ)^8*(m^112*(W.α-1))<m^8*1 by rwa [mul_one])
  have e : W.α-1<1/100 := by linarith only [mulsmall,mul_le_mul_of_nonneg_right huge.le (sub_nonneg.mpr W.gt_one.le)]
  exact ⟨e,(pow_le_pow_right₀ W.gamma_spec.1.le (by decide : 7≤8)).trans (W.gamma_spec.2.1 ▸ (by linarith : W.α≤101/100))⟩
end AlgebraicWord

/-- All levels before the first pulse in exponent order are beaten by the
end of the pulse, provided a low-weight gap follows the pulse at the high end.
Constants 4 and 9/2 leave strict slack uniformly over all labels. -/
theorem pulse_wins (right left mask : Finset ℕ) (u H k : ℕ) {z y : ℝ} (z1 : 1<z) (near : z^8-1≤1/100) (z7 : z^7≤101/100) (yp : 0≤y)
    (ends : u+H≤k) (long : 10≤(z^8)^H) (gap : 100≤(z^8)^(k-(u+H)))
    (closed : let s := eightRows right left (slide (range H) u) mask; roundLevel s z y k=roundLevel s z y 0) :
    let s := eightRows right left (slide (range H) u) mask
    (∀ i<8*u,(z^8-1)*backwards (pack s) z y i<4) ∧ 9/2≤roundLevel s z y (u+H) := by
  let pulse := slide (range H) u; let s := eightRows right left pulse mask; let a := z^8
  have zp := zero_lt_one.trans z1; have ap : 1<a := one_lt_pow₀ z1 (by decide : 8≠0)
  have hp : 0<H := by
    by_contra! h
    have e : H=0 := by omega
    norm_num [e] at long
  have kp : 0<k := by omega
  have glob (n) : roundWeight s z n≤8*z^7 := (weight_bounds z1.le n).1
  have off {n : ℕ} (h : n<u ∨ u+H≤n) : roundWeight s z n≤3*z^7 := by
    apply (weight_bounds (right := right) (left := left) (pulse := pulse) (mask := mask) z1.le n).2.1
    intro mem; obtain ⟨j,hj,eq⟩ := mem_slide.mp mem; have t := mem_range.mp hj; omega
  have on (i) (hi : i<H) : 5≤roundWeight s z (u+i) := (weight_bounds z1.le _).2.2 (mem_slide.mpr ⟨i,mem_range.mpr hi,rfl⟩)
  let R := roundLevel s z y
  change R k=R 0 at closed
  have bd0 : R 0≤8*z^7 := by
    have w := round_upper (s := s) (y := y) z1 0 k (fun i _=>glob (0+i))
    simp only [Nat.zero_add] at w; change R k≤8*z^7+(R 0-8*z^7)/a^k at w; rw [closed] at w
    have g : 1<a^k := one_lt_pow₀ ap kp.ne'
    by_contra! more; have l : (R 0-8*z^7)*a^k≤R 0-8*z^7 := (le_div_iff₀ (zero_lt_one.trans g)).mp (by linarith only [w]); nlinarith only [l,mul_pos (sub_pos.mpr more) (sub_pos.mpr g)]
  have cap (i : ℕ) : R i≤8*z^7 := by
    have w := round_upper (s := s) (y := y) z1 0 i (fun j _=>glob (0+j)); simp only [Nat.zero_add] at w
    exact w.trans (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bd0) (pow_nonneg (zero_le_one.trans ap.le) _)))
  have base : R 0≤3*z^7+1/10 := by
    let t := k-(u+H)
    have w := round_upper (s := s) (y := y) z1 (u+H) t (fun j _=>off (Or.inr (Nat.le_add_right ..)))
    change R (u+H+t)≤3*z^7+(R (u+H)-3*z^7)/a^t at w; rw [show u+H+t=k by dsimp [t]; omega,closed] at w
    apply w.trans; apply add_le_add le_rfl; apply (div_le_iff₀ (pow_pos (zero_lt_one.trans ap) t)).mpr
    change 100≤a^t at gap; linarith only [cap (u+H),gap,z7,pow_nonneg zp.le 7]
  refine ⟨?_,?_⟩
  · intro i hi; let t := i/8; let c := i%8; have tc : 8*t+c=i := by dsimp [t,c]; omega
    have tu : t≤u := by dsimp [t]; omega
    have w := round_upper (s := s) (y := y) z1 0 t (fun j hj=>off (Or.inl (by dsimp [t] at *; omega)))
    simp only [Nat.zero_add] at w; change R t≤3*z^7+(R 0-3*z^7)/a^t at w
    have cb : (c:ℝ)≤8 := by exact_mod_cast (Nat.le_of_lt (Nat.mod_lt i (by decide : 0<8)))
    have rem := backwards_remainder (pack s) z1.le yp (8*t) c; rw [tc] at rem
    have re := mul_le_mul_of_nonneg_left rem (sub_nonneg.mpr ap.le)
    have d : (R 0-3*z^7)/a^t≤1/10 := (div_le_iff₀ (pow_pos (zero_lt_one.trans ap) _)).mpr (by linarith only [base,one_le_pow₀ ap.le (n := t)])
    rw [mul_add] at re; change (a-1)*backwards (pack s) z y i≤R t+(a-1)*c at re
    change (a-1)*backwards (pack s) z y i<4; linarith only [re,w,d,z7,mul_le_mul near cb (Nat.cast_nonneg _) (by norm_num)]
  · have w := round_lower (s := s) (y := y) z1 u H on
    change 5+(R u-5)/a^H≤R (u+H) at w
    have p : 0≤R u := mul_nonneg (sub_nonneg.mpr ap.le) (div_nonneg (add_nonneg yp (sum_nonneg (fun _ _=>pow_nonneg zp.le _))) (pow_nonneg zp.le _))
    have le : -(1/2:ℝ)≤(R u-5)/a^H := (le_div_iff₀ (pow_pos (zero_lt_one.trans ap) _)).mpr (by change 10≤a^H at long; linarith only [p,long])
    linarith only [w,le]

end SynchronousBinary.Six.Word
