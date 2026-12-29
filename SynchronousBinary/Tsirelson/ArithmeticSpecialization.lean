import SynchronousBinary.Tsirelson.ArithmeticPolynomial
import Mathlib.Tactic.FieldSimp

/-! Appendix A.3. Uniform denominator estimates on the specialization line.
The word normalization is that the threshold is one, so an unused letter has
cost bounded below by a positive constant divided by the line parameter. -/

set_option autoImplicit false
noncomputable section

namespace SynchronousBinary.Tsirelson.Word

open Polynomial Filter Topology

namespace RationalLine

variable (r : RationalLine)

/-- Both height estimates hold at all sufficiently large integers, before
restricting to any progression or to good specializations. -/
theorem reduced :
    ∃ (k : ℕ) (K : ℝ), 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∃ A B : ℕ, 0 < B ∧ Nat.Coprime A B ∧ A * B ≤ n ^ k ∧
        (n : ℝ) ^ 2 ≤ K * B ∧ (B : ℝ) * |r.value n| = A := by
  obtain ⟨K, hK, hgcd⟩ := r.bounded_gcd
  refine ⟨(r.num.natDegree + 1) + (r.den.natDegree + 1), 2 * K, by positivity, ?_⟩
  filter_upwards [r.den_bound, eval_bound r.num, eval_bound r.den, eventually_gt_atTop 0]
    with n hn hnum hden hn'
  let a := (r.num.eval (n : ℤ)).natAbs
  let b := (r.den.eval (n : ℤ)).natAbs
  let g := Nat.gcd a b
  let A := a / g
  let B := b / g
  change n ^ 2 ≤ 2 * b at hn
  have hb : 0 < b := by have : 0 < n ^ 2 := by positivity
                        omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hb
  have ha' : A * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hb' : B * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hB : 0 < B := Nat.pos_of_ne_zero (fun hz => by rw [hz, zero_mul] at hb'; omega)
  refine ⟨A, B, hB, Nat.coprime_div_gcd_div_gcd hg, ?_, ?_, ?_⟩
  · rw [pow_add]
    exact Nat.mul_le_mul ((Nat.div_le_self a g).trans hnum) ((Nat.div_le_self b g).trans hden)
  · have hh : n ^ 2 ≤ 2 * K * B := by
      refine hn.trans ?_
      rw [← hb', mul_comm B, mul_assoc 2 K B]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hgcd n))
    exact_mod_cast hh
  · have hev : |r.value n| = (a : ℝ) / b := by
      rw [value, abs_div, ← Int.cast_abs, ← Int.cast_abs, ← Int.natCast_natAbs,
        ← Int.natCast_natAbs, Int.cast_natCast, Int.cast_natCast]
    rw [hev, ← ha', ← hb', Nat.cast_mul, Nat.cast_mul]
    field_simp

/-- The size of the common unit for rational ratios in Proposition 9.2(iii).
The identity with the rational function is only used at rational specializations. -/
theorem good_ratio {L : ℝ} (hL : 0 < L) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ α β : ℝ, 0 < α → 0 < β → β ≤ L * n →
        (Irrational (α / β) ∨ α / β = |r.value n|) → GoodRatio k n C α β := by
  obtain ⟨k,K,hK,he⟩ := r.reduced
  refine ⟨k, L * K, by positivity, ?_⟩
  filter_upwards [he, eventually_gt_atTop 0] with n hn hn'
  obtain ⟨A,B,hB,hc,hh,hd,hv⟩ := hn
  intro α β hα hβ hβ' hrat
  rcases hrat with hi | hr
  · exact .inl hi
  rw [← hr, ← mul_div_assoc, div_eq_iff hβ.ne'] at hv
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hn'' : (0 : ℝ) < n := by exact_mod_cast hn'
  have hA : 0 < A := Nat.pos_of_ne_zero fun hz => by
    rw [hz, Nat.cast_zero, zero_mul] at hv
    exact (mul_pos hB' hα).ne' hv
  refine .inr ⟨A, B, β / B, hA, hB, hc, hh, by positivity, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hB' hn'']
    calc
      β * n ≤ L * n * n := mul_le_mul_of_nonneg_right hβ' hn''.le
      _ = L * (n : ℝ)^2 := by ring
      _ ≤ L * (K * B) := mul_le_mul_of_nonneg_left hd hL.le
      _ = _ := by ring
  · rw [← mul_div_assoc, eq_div_iff hB'.ne', mul_comm α, hv]
  · rw [mul_div_cancel₀ _ hB'.ne']

/-- The unused-gap sum has denominator larger than every reciprocal unused
gap in threshold units. The sum may be irrational at some specializations. -/
theorem unused_denominator {κ : Type*} [Fintype κ] {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : ℕ) (y : κ → ℝ),
      (∀ j, c ≤ (n : ℝ) * y j) →
      ((¬ ∃ q : ℚ, (∑ j, y j) = q) ∨ (∑ j, y j) * P = r.value n) →
      DenominatorTest P y := by
  obtain ⟨_,K,hK,he⟩ := r.reduced
  filter_upwards [he, eventually_gt_atTop 0,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (K / c))]
      with n hn hn' hnb
  obtain ⟨A,B,_,hcop,_,hd,hv⟩ := hn
  intro P y hy hrat
  rcases hrat with hi | hr
  · exact .inl hi
  have hn'' : (0 : ℝ) < n := by exact_mod_cast hn'
  have hy' (j : κ) : 0 < y j := pos_of_mul_pos_right (hc.trans_le (hy j)) hn''.le
  refine .inr ⟨A, B, hcop.symm, ?_, ?_⟩
  · have hsum := Finset.sum_nonneg (s := Finset.univ) (fun j _ => (hy' j).le)
    rw [← hr, abs_of_nonneg (mul_nonneg hsum (Nat.cast_nonneg _))] at hv
    exact hv
  intro j
  have hnc := (div_lt_iff₀ hc).mp hnb
  apply lt_of_mul_lt_mul_left _ hK.le
  calc
    K * 1 = K := by ring
    _ < n * c := hnc
    _ ≤ n * (n * y j) := mul_le_mul_of_nonneg_left (hy j) hn''.le
    _ = (n : ℝ)^2 * y j := by ring
    _ ≤ K * B * y j := mul_le_mul_of_nonneg_right hd (hy' j).le
    _ = _ := by ring

end RationalLine

end SynchronousBinary.Tsirelson.Word
