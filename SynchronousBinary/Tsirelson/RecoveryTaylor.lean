import SynchronousBinary.UniformTaylorBounds
import Mathlib.Algebra.Field.GeomSum

/-!
# The uniform noncommutative expansion in (6.3)

Differentiate the trace of a power first. Cyclicity removes the index of the
first insertion of G. The remaining derivative is the divided-difference sum.
The norm estimate is local on the unit interval and independent of dimension.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
namespace SynchronousBinary.Tsirelson.Recovery
open Finset

/-- Divided difference of the derivative of the primitive monomial
x^(n+1)/(n+1), including its diagonal value. -/
def powDiff (n : ℕ) (x y : ℝ) := ∑ j ∈ range n, x ^ j * y ^ (n - 1 - j)

theorem powDiff_of_ne (n : ℕ) (x y : ℝ) (hxy : x ≠ y) :
    powDiff n x y = (x ^ n - y ^ n) / (x - y) := by
  apply (eq_div_iff (sub_ne_zero.mpr hxy)).mpr
  exact geom_sum₂_mul x y n

theorem powDiff_self (n : ℕ) (x : ℝ) : powDiff n x x = (n : ℝ) * x^(n-1) := by
  unfold powDiff
  have he (j : ℕ) (hj : j ∈ range n) : x^j * x^(n - 1 - j) = x^(n-1) := by
    have hle : j ≤ n - 1 := Nat.le_pred_of_lt (mem_range.mp hj)
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [sum_congr rfl he, sum_const, card_range, nsmul_eq_mul]

private theorem local_taylor (f g h k : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t)
    (hh : ∀ t, HasDerivAt h (k t) t)
    (hk : ∀ t, |t| ≤ 1 → ‖k t‖ ≤ C)
    (t : ℝ) (ht : |t| ≤ 1) :
    ‖f t - f 0 - t * g 0 - t^2 / 2 * h 0‖ ≤ C * |t|^3 := by
  have hs (s : ℝ) (hst : |s| ≤ |t|) :
      ‖g s - g 0 - s * h 0‖ ≤ C * |s|^2 := by
    have hd (u : ℝ) : HasDerivAt (fun a => g a - g 0 - a * h 0) (h u - h 0) u := by
      simpa using! ((hg u).sub_const (g 0)).sub ((hasDerivAt_id u).mul_const (h 0))
    have hb (u : ℝ) (hus : |u| ≤ |s|) : ‖h u - h 0‖ ≤ C * |s| :=
      (UniformTaylor.norm_sub_le h k u C hh
        (fun a ha => hk a (ha.trans (hus.trans (hst.trans ht))))).trans
          (mul_le_mul_of_nonneg_left hus hC)
    have ha := UniformTaylor.norm_sub_le _ _ s (C * |s|) hd hb
    simpa only [sub_self,zero_mul,sub_zero,pow_two,mul_assoc] using ha
  have hd (u : ℝ) : HasDerivAt
      (fun a => f a - f 0 - a * g 0 - a^2 / 2 * h 0) (g u - g 0 - u * h 0) u := by
    have hq : HasDerivAt (fun a : ℝ => a^2 / 2) u u := by
      convert ((hasDerivAt_id u).pow 2).div_const 2 using 1 <;> first | rfl | norm_num
    simpa using! (((hf u).sub_const (f 0)).sub ((hasDerivAt_id u).mul_const (g 0))).sub
      (hq.mul_const (h 0))
  have ha := UniformTaylor.norm_sub_le _ _ t (C * |t|^2) hd (fun s hst =>
    (hs s hst).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg s) hst 2) hC))
  simpa only [sub_self,zero_mul,sub_zero,zero_pow (by decide : 2 ≠ 0),zero_div,
    pow_succ,mul_assoc] using ha

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The derivative of a power along a line in a noncommutative algebra. -/
def insertion (D G : A) (n : ℕ) :=
  ∑ j ∈ range n, D ^ (n.pred - j) * G * D ^ j

private def insertion₂ (D G : A) (n : ℕ) :=
  ∑ j ∈ range n, (insertion D G (n.pred - j) * G * D ^ j +
    D ^ (n.pred - j) * G * insertion D G j)

private theorem derivative_power (D G : A) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (D + t • G) ^ n) (insertion (D + s • G) G n) s := by
  have h : HasDerivAt (fun t : ℝ => D + t • G) G s := by
    simpa using! ((hasDerivAt_id s).smul_const G).const_add D
  exact h.fun_pow' n

private theorem derivative_insertion (D G : A) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => insertion (D + t • G) G n)
      (insertion₂ (D + s • G) G n) s := by
  unfold insertion₂
  exact HasDerivAt.fun_sum (fun j _ =>
    ((derivative_power D G (n.pred - j) s).mul_const G).fun_mul (derivative_power D G j s))

private theorem trace_insertion (τ : A →L[ℝ] ℝ) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (D G : A) (n : ℕ) :
    τ (insertion D G n) = n * τ (G * D ^ n.pred) := by
  unfold insertion
  rw [map_sum]
  have he (j : ℕ) (hj : j ∈ range n) :
      τ (D ^ (n.pred - j) * G * D ^ j) = τ (G * D ^ n.pred) := by
    have hle : j ≤ n.pred := Nat.le_pred_of_lt (mem_range.mp hj)
    rw [mul_assoc, ht, mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
  rw [sum_congr rfl he, sum_const, card_range, nsmul_eq_mul]


private def singleBound (R : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, R^(n.pred - j) * R^j

private def doubleBound (R : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, (singleBound R (n.pred - j) * R^j +
    R^(n.pred - j) * singleBound R j)

/-- A dimension-independent remainder constant. -/
def powerBound (R : ℝ) (n : ℕ) : ℝ := |doubleBound (R + 1) n|

theorem powerBound_nonneg (R : ℝ) (n : ℕ) : 0 ≤ powerBound R n := abs_nonneg _

variable [NormOneClass A]

private theorem bound_insertion (D G : A) {R : ℝ} (hD : ‖D‖ ≤ R) (hG : ‖G‖ ≤ 1)
    (n : ℕ) : ‖insertion D G n‖ ≤ singleBound R n := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  have hpow (a : ℕ) : ‖D^a‖ ≤ R^a :=
    (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hD a)
  have h1 : ‖D^(n.pred-j) * G‖ ≤ R^(n.pred-j) :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hG).trans (hpow _))
  exact (norm_mul_le _ _).trans (mul_le_mul h1 (hpow _) (norm_nonneg _)
    ((norm_nonneg _).trans h1))

private theorem bound_insertion₂ (D G : A) {R : ℝ} (hD : ‖D‖ ≤ R) (hG : ‖G‖ ≤ 1)
    (n : ℕ) : ‖insertion₂ D G n‖ ≤ doubleBound R n := by
  have hpow (a : ℕ) : ‖D^a‖ ≤ R^a :=
    (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hD a)
  have hmul {a b : A} {p q : ℝ} (hp : ‖a‖ ≤ p) (hq : ‖b‖ ≤ q) :
      ‖a * G * b‖ ≤ p * q := by
    have h1 : ‖a * G‖ ≤ p :=
      (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hG).trans hp)
    exact (norm_mul_le _ _).trans (mul_le_mul h1 hq (norm_nonneg _) ((norm_nonneg _).trans hp))
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  apply (norm_add_le _ _).trans
  exact add_le_add (hmul (bound_insertion D G hD hG _) (hpow _))
    (hmul (hpow _) (bound_insertion D G hD hG _))

/-- Second-order expansion of a primitive monomial before resolving the
spectral projections. -/
theorem power_taylor (τ : A →L[ℝ] ℝ) (ht : ∀ a b, τ (a*b) = τ (b*a)) (hτ : ‖τ‖ ≤ 1)
    (D G : A) {R : ℝ} (hD : ‖D‖ ≤ R) (hG : ‖G‖ ≤ 1)
    (n : ℕ) (t : ℝ) (hu : |t| ≤ 1) :
    |(τ ((D + t • G)^(n+1)) - τ (D^(n+1))) / ((n : ℝ)+1) -
      t * τ (G * D ^ n) - t^2/2 * τ (G * insertion D G n)| ≤ powerBound R n * |t|^3 := by
  let f (s : ℝ) := τ ((D + s • G)^(n+1)) / ((n : ℝ)+1)
  let g (s : ℝ) := τ (G * (D + s • G)^n)
  let h (s : ℝ) := τ (G * insertion (D + s • G) G n)
  let k (s : ℝ) := τ (G * insertion₂ (D + s • G) G n)
  have hf (s : ℝ) : HasDerivAt f (g s) s := by
    have hd := (τ.hasFDerivAt.comp_hasDerivAt s (derivative_power D G (n+1) s)).div_const
      ((n : ℝ) + 1)
    rw [trace_insertion τ ht, Nat.pred_succ, Nat.cast_succ,
      mul_div_cancel_left₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)] at hd
    exact hd
  have hg (s : ℝ) : HasDerivAt g (h s) s :=
    τ.hasFDerivAt.comp_hasDerivAt s ((derivative_power D G n s).const_mul G)
  have hh (s : ℝ) : HasDerivAt h (k s) s :=
    τ.hasFDerivAt.comp_hasDerivAt s ((derivative_insertion D G n s).const_mul G)
  have hk (s : ℝ) (hs : |s| ≤ 1) : ‖k s‖ ≤ powerBound R n := by
    have he : ‖D + s • G‖ ≤ R + 1 := by
      refine (norm_add_le _ _).trans (add_le_add hD ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) hG).trans hs
    refine (τ.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hτ).trans ?_)
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hG).trans ?_)
    exact (bound_insertion₂ _ G he hG n).trans (le_abs_self _)
  have hb := local_taylor f g h k _ (powerBound_nonneg R n) hf hg hh hk t hu
  simpa only [f,g,h,zero_smul,add_zero,Real.norm_eq_abs,sub_div] using hb


variable {ι : Type*} [Fintype ι]

omit [NormOneClass A] in
private theorem spectral_power (D : A) (d : ι → ℝ) (P : ι → A)
    (hp : ∑ u, P u = 1) (hd : ∀ u, P u * D = d u • P u) (n : ℕ) :
    D^n = ∑ u, (d u)^n • P u := by
  induction n with
  | zero => simp [hp]
  | succ n ih =>
    rw [pow_succ, ih, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [smul_mul_assoc, hd, smul_smul, pow_succ]

omit [NormOneClass A] in
private theorem spectral_insertion (τ : A →L[ℝ] ℝ)
    (ht : ∀ a b, τ (a*b) = τ (b*a)) (D G : A)
    (d : ι → ℝ) (P : ι → A) (hp : ∑ u, P u = 1) (hd : ∀ u, P u * D = d u • P u)
    (n : ℕ) : τ (G * insertion D G n) =
      ∑ u, ∑ v, powDiff n (d u) (d v) * τ (P u * G * P v * G) := by
  have he (j : ℕ) :
      τ (G * (D ^ (n.pred - j) * G * D ^ j)) =
        ∑ u, ∑ v, (d u ^ j * d v ^ (n-1-j)) * τ (P u * G * P v * G) := by
    rw [← mul_assoc G, ht, ← mul_assoc, ← mul_assoc,
      spectral_power D d P hp hd j, spectral_power D d P hp hd (n.pred-j)]
    rw [sum_mul, sum_mul, sum_mul, map_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum, sum_mul, map_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc,
      map_smul, smul_eq_mul, Nat.pred_eq_sub_one]
  rw [insertion, mul_sum, map_sum]
  simp only [he, powDiff, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Equation (6.3) for primitive monomials. The bound applies to every
tracial realization with the same norm bounds, including those varying with t. -/
theorem spectral_taylor (τ : A →L[ℝ] ℝ)
    (ht : ∀ a b, τ (a*b) = τ (b*a)) (hτ : ‖τ‖ ≤ 1)
    (D G : A) {R : ℝ} (hD : ‖D‖ ≤ R) (hG : ‖G‖ ≤ 1)
    (d : ι → ℝ) (P : ι → A) (hp : ∑ u, P u = 1)
    (hd : ∀ u, P u * D = d u • P u)
    (n : ℕ) (t : ℝ) (hu : |t| ≤ 1) :
    |(τ ((D + t • G)^(n+1)) - τ (D^(n+1))) / ((n : ℝ)+1) -
      t * (∑ u, d u ^ n * τ (P u * G)) -
      t^2/2 * (∑ u, ∑ v, powDiff n (d u) (d v) * τ (P u * G * P v * G))| ≤
      powerBound R n * |t|^3 := by
  have he : τ (G * D^n) = ∑ u, d u ^ n * τ (P u * G) := by
    rw [ht, spectral_power D d P hp hd, sum_mul, map_sum]
    simp only [smul_mul_assoc, map_smul, smul_eq_mul]
  have hb := power_taylor τ ht hτ D G hD hG n t hu
  rw [he, spectral_insertion τ ht D G d P hp hd n] at hb
  exact hb

end SynchronousBinary.Tsirelson.Recovery
