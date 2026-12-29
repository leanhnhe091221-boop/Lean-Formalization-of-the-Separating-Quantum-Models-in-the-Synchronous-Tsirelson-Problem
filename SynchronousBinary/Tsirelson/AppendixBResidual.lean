import SynchronousBinary.Tsirelson.AppendixBResidualData
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Appendix B.1. Translate the checked integer inequalities to the Rayleigh
quotient and the squared residual of the rational band operator, including the
four exterior rows. No isolation or multiplicity assertion is needed here. -/
set_option autoImplicit false
namespace SynchronousBinary.Tsirelson.AppendixB

/-- Formula (14.2) on the zero extension, at every integer site. -/
def action (v : List ℤ) (i : ℤ) : ℚ := (band8 v i : ℚ) / 8

theorem action_formula (v : List ℤ) (i : ℤ) :
    action v i =
      (1/2 + if i % 2 = 0 then -(i : ℚ) else i) * site v i +
      (if i % 2 = 0 then 1 else 5/2 : ℚ) * site v (i - 1) +
      (if i % 2 = 0 then 5/2 else 1 : ℚ) * site v (i + 1) -
      (5/8 : ℚ) * (site v (i - 2) + (site v (i + 2) : ℚ)) := by
  by_cases h : i % 2 = 0 <;> simp [action, band8, h] <;> ring

theorem site_outside {v : List ℤ} (hv : v.length = 96) {i : ℤ}
    (hi : i < -48 ∨ 47 < i) : site v i = 0 := by
  unfold site
  split
  · rfl
  · exact List.getD_eq_default _ _ (by omega)

theorem action_outside {v : List ℤ} (hv : v.length = 96) {i : ℤ}
    (hi : i < -50 ∨ 49 < i) : action v i = 0 := by
  rw [action, band8, site_outside hv (i := i) (by omega),
    site_outside hv (i := i-1) (by omega), site_outside hv (i := i+1) (by omega),
    site_outside hv (i := i-2) (by omega), site_outside hv (i := i+2) (by omega)]
  simp

/-- Sum from site −50 through site 49, inclusive. -/
def rows (f : ℤ → ℚ) : ℚ := ∑ k ∈ Finset.range 100, f ((k : ℤ) - 50)

def normSq (v : List ℤ) : ℚ := rows (fun i => (site v i : ℚ)^2)

def rayleigh (v : List ℤ) : ℚ :=
  rows (fun i => (site v i : ℚ) * action v i) / normSq v

/-- The inside residual and outside leakage, summed over their disjoint supports. -/
def residualSq (v : List ℤ) (s : ℚ) : ℚ :=
  rows (fun i => (action v i - s * site v i)^2)

def Bounds (v : List ℤ) (a : ℚ) : Prop :=
  v.length = 96 ∧ 0 < normSq v ∧ |rayleigh v - a| < 1 / 10^12 ∧
    residualSq v (rayleigh v) < (1 / 10^56) * normSq v

theorem Check.bounds {v : List ℤ} {A N P : ℤ} (hc : Check v A N P) :
    Bounds v ((A : ℚ) / 10^15) := by
  obtain ⟨hl,hn,hn',hp',hlo,hhi,hr⟩ := hc
  have hnq : 0 < (N : ℚ) := by exact_mod_cast hn
  have hn'₁ : normSq v = (N : ℚ) := by
    unfold normSq rows
    unfold allRows at hn'
    simpa only [Int.cast_sum, Int.cast_pow] using congrArg (fun z : ℤ => (z : ℚ)) hn'
  have hp'₁ : rayleigh v = (P : ℚ) / (8 * N) := by
    unfold rayleigh
    rw [hn'₁]
    have hp : (∑ k ∈ Finset.range 100,
        (site v ((k : ℤ)-50) : ℚ) * band8 v ((k : ℤ)-50)) = (P : ℚ) := by
      unfold allRows at hp'
      exact_mod_cast hp'
    simp only [rows, action, ← mul_div_assoc, ← Finset.sum_div, hp]
    field_simp
  unfold Bounds
  rw [hn'₁, hp'₁]
  refine ⟨hl, hnq, ?_, ?_⟩
  · have hlo' : -(8 * (N : ℚ) * 1000) < 10^15 * P - 8 * (N : ℚ) * A := by exact_mod_cast hlo
    have hhi' : 10^15 * (P : ℚ) - 8 * (N : ℚ) * A < 8 * N * 1000 := by exact_mod_cast hhi
    rw [abs_lt]
    constructor <;> field_simp <;> linarith only [hlo',hhi']
  · let E := allRows (fun i => (N * band8 v i - P * site v i)^2)
    have hr' : (10:ℚ)^56 * E < 64 * (N : ℚ)^3 := by exact_mod_cast hr
    have he : residualSq v ((P : ℚ) / (8*N)) = (E : ℚ) / (64 * N^2) := by
      unfold residualSq rows E allRows
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold action
      push_cast
      field_simp
      ring
    rw [he]
    field_simp
    linarith only [hr']

/-- Appendix B.1, both rational inequalities for each of the four printed seeds. -/
theorem residual_certificates :
    Bounds trial0 (-3744173026696347 / 10^15) ∧
    Bounds trial1 (-2880215299203793 / 10^15) ∧
    Bounds trial2 (-1697559107601476 / 10^15) ∧
    Bounds trial3 (4022491213863397 / 10^15) := by
  obtain ⟨⟨_, _, h₀⟩, ⟨_, _, h₁⟩, ⟨_, _, h₂⟩, ⟨_, _, h₃⟩⟩ := checkedTrials
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Int.cast_neg, Int.cast_ofNat] using h₀.bounds
  · simpa only [Int.cast_neg, Int.cast_ofNat] using h₁.bounds
  · simpa only [Int.cast_neg, Int.cast_ofNat] using h₂.bounds
  · simpa only [Int.cast_ofNat] using h₃.bounds

end SynchronousBinary.Tsirelson.AppendixB

