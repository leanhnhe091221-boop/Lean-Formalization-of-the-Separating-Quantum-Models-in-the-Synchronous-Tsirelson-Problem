import SynchronousBinary.Tsirelson.ArithmeticDenominator
import SynchronousBinary.Tsirelson.WordUnused
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Polynomial.Basic

/-! Appendix A.3. Bézout bound and growth at positive integers.
The numerator and denominator may have common content. Only coprimality over
the rational field and a lower bound on the degree of the denominator are used. -/

set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word

open Polynomial Filter Topology

/-- A presentation of a rational function as required in (A.3). -/
structure RationalLine where
  num : ℤ[X]
  den : ℤ[X]
  coprime : IsCoprime (num.map (Int.castRingHom ℚ)) (den.map (Int.castRingHom ℚ))
  degree : 2 ≤ den.natDegree

namespace RationalLine

variable (r : RationalLine)

def value (n : ℕ) : ℝ := ((r.num.eval (n : ℤ) : ℤ) : ℝ) / ((r.den.eval (n : ℤ) : ℤ) : ℝ)

/-- The nonzero integral resultant bounds the common divisors of all specialized pairs. -/
theorem bounded_gcd :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ,
      Nat.gcd (r.num.eval (n : ℤ)).natAbs (r.den.eval (n : ℤ)).natAbs ≤ K := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hR : r.num.resultant r.den ≠ 0 := by
    have h := resultant_ne_zero _ _ r.coprime
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
        resultant_map_map] at h
    exact fun hz => h (by rw [hz, map_zero])
  obtain ⟨u,v,_,_,huv⟩ := exists_mul_add_mul_eq_C_resultant r.num r.den le_rfl le_rfl
    (.inr (by have := r.degree; omega))
  refine ⟨_, Int.natAbs_pos.mpr hR, fun n => Nat.le_of_dvd (Int.natAbs_pos.mpr hR) ?_⟩
  have h := congrArg (eval (n : ℤ)) huv
  simp only [eval_add, eval_mul, eval_C] at h
  rw [← h]
  let g := Nat.gcd (r.num.eval (n : ℤ)).natAbs (r.den.eval (n : ℤ)).natAbs
  have ha : (g : ℤ) ∣ r.num.eval (n : ℤ) := by
    rw [← Int.dvd_natAbs]
    exact_mod_cast Nat.gcd_dvd_left _ _
  have hb : (g : ℤ) ∣ r.den.eval (n : ℤ) := by
    rw [← Int.dvd_natAbs]
    exact_mod_cast Nat.gcd_dvd_right _ _
  have hd := dvd_add (dvd_mul_of_dvd_left ha (eval (n : ℤ) u))
    (dvd_mul_of_dvd_left hb (eval (n : ℤ) v))
  rw [← Int.dvd_natAbs] at hd
  exact_mod_cast hd

private lemma eval_nat (p : ℤ[X]) (n : ℕ) :
    (p.map (Int.castRingHom ℝ)).eval (n : ℝ) = ((p.eval (n : ℤ) : ℤ) : ℝ) := by
  simpa only [eval_map, Int.coe_castRingHom, Int.cast_natCast] using
    (eval₂_at_apply (p := p) (Int.castRingHom ℝ) (n : ℤ))

private lemma cast_abs (x : ℤ) : (x.natAbs : ℝ) = |(x : ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

theorem eval_bound (p : ℤ[X]) :
    ∀ᶠ n : ℕ in atTop, (p.eval (n : ℤ)).natAbs ≤ n ^ (p.natDegree + 1) := by
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have ht := div_tendsto_atTop_zero_of_degree_lt (p.map (Int.castRingHom ℝ))
    (X ^ (p.natDegree + 1)) (by
      rw [degree_map_eq_of_injective hinj, degree_X_pow]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))
  have hh := (ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))).abs
  filter_upwards [hh.eventually_lt_const (show |(0 : ℝ)| < 1 by simp),
    eventually_gt_atTop 0] with n hn hn'
  simp only [Function.comp_apply, eval_nat, eval_pow, eval_X, abs_div,
    abs_pow, Nat.abs_cast, ← cast_abs] at hn
  have h := (div_lt_iff₀ (show (0 : ℝ) < n ^ (p.natDegree + 1) by positivity)).mp hn
  rw [one_mul] at h
  exact_mod_cast h.le

theorem den_bound :
    ∀ᶠ n : ℕ in atTop, n ^ 2 ≤ 2 * (r.den.eval (n : ℤ)).natAbs := by
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hdeg := r.degree
  have h0 : r.den ≠ 0 := by
    intro h
    simp [h] at hdeg
  have ht := div_tendsto_atTop_leadingCoeff_div_of_degree_eq (r.den.map (Int.castRingHom ℝ))
    (X ^ r.den.natDegree) (by
      rw [degree_map_eq_of_injective hinj, degree_X_pow, degree_eq_natDegree h0])
  rw [leadingCoeff_X_pow, div_one, leadingCoeff_map_of_injective hinj, Int.coe_castRingHom] at ht
  have hh := (ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))).abs
  have hl : (1 : ℝ) / 2 < |(r.den.leadingCoeff : ℝ)| := by
    rw [← cast_abs]
    have h := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr h0)
    have h' : (1 : ℝ) ≤ r.den.leadingCoeff.natAbs := by exact_mod_cast h
    linarith
  filter_upwards [hh.eventually_const_le hl, eventually_gt_atTop 0] with n hn hn'
  simp only [Function.comp_apply, eval_nat, eval_pow, eval_X, abs_div,
    abs_pow, Nat.abs_cast, ← cast_abs] at hn
  have h := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2)
    (show (0 : ℝ) < n ^ r.den.natDegree by positivity)).mp hn
  rw [one_mul, mul_comm] at h
  exact (Nat.pow_le_pow_right hn' hdeg).trans (by exact_mod_cast h)

end RationalLine

end SynchronousBinary.Tsirelson.Word
