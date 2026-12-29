import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Appendix B.3. A real number with a certified symmetric enclosure.
Integer arithmetic uses scale 10^32. Rounding out after products and
reciprocals costs at most two units, one per midpoint and radius. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixB
set_option maxHeartbeats 900000

def scale : ℕ := 10^32

theorem scale_pos : 0 < scale := by decide

structure Val where
  real : ℝ
  mid : ℤ
  rad : ℕ
  bound : |real * scale - mid| ≤ (rad : ℝ)

namespace Val

private theorem ediv_err (n d : ℤ) (hd : d ≠ 0) :
    |(n : ℝ) - ((n / d : ℤ) : ℝ) * d| ≤ |(d : ℝ)| := by
  have hlo : (0 : ℝ) ≤ ((n % d : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg n hd
  have hhi : ((n % d : ℤ) : ℝ) < (d.natAbs : ℝ) := by
    rw [← Int.cast_natCast (R := ℝ)]
    exact Int.cast_lt.mpr (Int.emod_lt n hd)
  have h : ((n % d : ℤ) : ℝ) = (n : ℝ) - ((n / d : ℤ) : ℝ) * d := by
    rw [Int.emod_def]
    push_cast
    ring
  rw [← h,abs_of_nonneg hlo,← Int.cast_abs,← Int.natCast_natAbs]
  simpa using hhi.le

private theorem div_err (n d : ℤ) (hd : d ≠ 0) :
    |(n : ℝ) / d - ((n / d : ℤ) : ℝ)| ≤ 1 := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hd')
  rw [← abs_mul,sub_mul,div_mul_cancel₀ _ hd',one_mul]
  exact ediv_err n d hd

private theorem round_upper (n d : ℕ) (hd : 0 < d) :
    (n : ℝ) / d ≤ ((n / d : ℕ) : ℝ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d), add_mul,one_mul]
  exact_mod_cast (Nat.lt_div_mul_add (a := n) hd).le

def frac (n : ℤ) (d : ℕ) (hd : 0 < d := by decide) : Val where
  real := n / (d : ℝ)
  mid := (n * scale) / d
  rad := 1
  bound := by
    have h := div_err (n * scale) d (by exact_mod_cast hd.ne')
    push_cast at h ⊢
    rwa [div_mul_eq_mul_div]

def center (m : ℤ) (r : ℕ) : Val where
  real := m / (scale : ℝ)
  mid := m
  rad := r
  bound := by
    have hs : (scale : ℝ) ≠ 0 := by exact_mod_cast scale_pos.ne'
    rw [div_mul_cancel₀ _ hs,sub_self,abs_zero]
    positivity

instance : Zero Val := ⟨center 0 0⟩
instance : One Val := ⟨center scale 0⟩

instance : Add Val := ⟨fun x y =>
  ⟨x.real + y.real,x.mid + y.mid,x.rad + y.rad,by
    push_cast
    rw [add_mul,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add x.bound y.bound)⟩⟩

instance : Sub Val := ⟨fun x y =>
  ⟨x.real - y.real,x.mid - y.mid,x.rad + y.rad,by
    push_cast
    rw [sub_mul,sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add x.bound y.bound)⟩⟩

instance : Neg Val := ⟨fun x =>
  ⟨-x.real,-x.mid,x.rad,by
    rw [Int.cast_neg,neg_mul,neg_sub_neg,abs_sub_comm]; exact x.bound⟩⟩

private theorem abs_mid (n : ℤ) : |(n : ℝ)| = (n.natAbs : ℝ) := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

private theorem round_bound (x : ℝ) (m : ℤ) (r d : ℕ) (hd : 0 < d)
    (h : |x * d - m| ≤ (r : ℝ)) :
    |x - ((m / (d : ℤ) : ℤ) : ℝ)| ≤ ((r / d + 2 : ℕ) : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : |x - (m : ℝ) / d| ≤ (r : ℝ) / d := by
    apply le_of_mul_le_mul_right _ hd'
    nth_rw 2 [← abs_of_pos hd']
    rw [← abs_mul,sub_mul,div_mul_cancel₀ _ hd'.ne',div_mul_cancel₀ _ hd'.ne']
    exact h
  have h2 := div_err m d (by exact_mod_cast hd.ne')
  rw [Int.cast_natCast] at h2
  apply (abs_sub_le _ ((m : ℝ) / d) _).trans
  rw [Nat.cast_add,Nat.cast_ofNat]
  linarith only [h1,h2,round_upper r d hd]

instance : Mul Val := ⟨fun x y =>
  ⟨x.real * y.real, (x.mid*y.mid) / scale,
    (x.rad*y.mid.natAbs + y.rad*x.mid.natAbs + x.rad*y.rad) / scale + 2, by
    apply round_bound _ _ _ _ scale_pos
    push_cast
    rw [show x.real * y.real * scale * scale - (x.mid : ℝ) * y.mid =
      (x.real*scale - x.mid) * y.mid + (y.real*scale - y.mid) * x.mid +
      (x.real*scale - x.mid) * (y.real*scale - y.mid) by ring]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_mid y.mid,abs_mid x.mid]
      exact add_le_add (mul_le_mul_of_nonneg_right x.bound (by positivity))
        (mul_le_mul_of_nonneg_right y.bound (by positivity))
    · rw [abs_mul]
      exact mul_le_mul x.bound y.bound (abs_nonneg _) (by positivity)⟩⟩

private theorem recip_err (x : Val) (hx : x.rad < x.mid.natAbs) :
    |x.real⁻¹ * scale - (scale : ℝ)^2 / x.mid| ≤
      (((scale^2 * x.rad : ℕ) : ℝ) /
       ((x.mid.natAbs * (x.mid.natAbs - x.rad) : ℕ) : ℝ)) := by
  have ht : (x.rad : ℝ) < |(x.mid : ℝ)| := by rw [abs_mid]; exact_mod_cast hx
  have hpos := lt_of_le_of_lt (Nat.cast_nonneg x.rad) ht
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hy : |(x.mid : ℝ)| - x.rad ≤ |x.real * scale| := by
    have h := x.bound
    rw [abs_sub_comm] at h
    have ht' := abs_sub_le (x.mid : ℝ) (x.real*scale) 0
    simp only [sub_zero] at ht'
    linarith only [h,ht']
  have hpos' : (0 : ℝ) < |x.real * scale| := lt_of_lt_of_le (sub_pos.mpr ht) hy
  have hm := abs_pos.mp hpos
  have hn := abs_pos.mp hpos'
  have hr : x.real ≠ 0 := left_ne_zero_of_mul hn
  have he : x.real⁻¹ * scale - (scale : ℝ)^2 / x.mid =
      ((scale : ℝ)^2 * (x.mid - x.real*scale)) / (x.mid * (x.real * scale)) := by
    field_simp
  rw [he,abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_sub_comm,abs_mul,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_sub hx.le,← abs_mid x.mid]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left x.bound (sq_nonneg _))
    (mul_pos hpos (sub_pos.mpr ht)) (mul_le_mul_of_nonneg_left hy hpos.le)

def recip (x : Val) (hx : x.rad < x.mid.natAbs) : Val where
  real := x.real⁻¹
  mid := (scale : ℤ)^2 / x.mid
  rad := (scale^2 * x.rad) / (x.mid.natAbs * (x.mid.natAbs - x.rad)) + 2
  bound := by
    have hm := Nat.lt_of_le_of_lt (Nat.zero_le _) hx
    have hd := Nat.mul_pos hm (Nat.sub_pos_of_lt hx)
    have h1 := div_err ((scale : ℤ)^2) x.mid (Int.natAbs_ne_zero.mp hm.ne')
    rw [Int.cast_pow,Int.cast_natCast] at h1
    apply (abs_sub_le _ ((scale : ℝ)^2 / x.mid) _).trans
    rw [Nat.cast_add,Nat.cast_ofNat]
    have h2 := (recip_err x hx).trans (round_upper _ _ hd)
    linarith only [h1,h2]

end Val
end SynchronousBinary.Tsirelson.AppendixB
