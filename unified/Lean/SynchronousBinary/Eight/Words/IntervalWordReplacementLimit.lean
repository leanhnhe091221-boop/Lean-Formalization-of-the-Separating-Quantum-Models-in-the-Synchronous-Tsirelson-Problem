import SynchronousBinary.Eight.Words.IntervalWordCycleWeights
import SynchronousBinary.Eight.Words.IntervalWordLengthLimits
import Mathlib.Analysis.SpecificLimits.Normed

/-! The actual cyclic word has squared replacement error 150*k^2/2^(3R),
and its contribution to the spectral coefficient comparison tends to zero. -/
namespace SynchronousBinary.IntervalWord
open Filter
open scoped Topology BigOperators

theorem cycle_replacement_formula {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (R : ℕ) :
    16*(3/(2:ℝ)^(3+3*R))*((word m S p R).length-1+1:ℕ)^2/(1/25)=
      cycleReplacementError S p R := by
  rw [cycle_length hm S p R,pow_add]
  norm_num [cycleReplacementError]
  ring

theorem cycle_replacement_error_tendsto {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 0<l) (hp : ∀ j l, l∈S → 0≤p j l)
    (hsum : ∀ j, ∑ l∈S, p j l=1) :
    Tendsto (cycleReplacementError S p) atTop (𝓝 0) := by
  have hlen := word_length_ratio m S p hS hp hsum
  have hgeo := tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ)<8)
  have h := ((hlen.pow 2).mul hgeo).const_mul 150
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hr : (R:ℝ)≠0 := by exact_mod_cast (show R≠0 by omega)
  dsimp only [cycleReplacementError]
  rw [pow_mul]
  norm_num
  field_simp

theorem cycle_comparison_error_tendsto {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 0<l) (hp : ∀ j l, l∈S → 0≤p j l)
    (hsum : ∀ j, ∑ l∈S, p j l=1) :
    Tendsto (cycleComparisonError S p) atTop (𝓝 0) := by
  change Tendsto (fun R : ℕ => 2/(257*(1/(2:ℝ)^(7+S.sup id)))*
    Real.sqrt (cycleReplacementError S p R)) atTop (𝓝 0)
  have h := (Real.continuous_sqrt.tendsto 0).comp (cycle_replacement_error_tendsto S p hS hp hsum)
  simpa only [Function.comp_apply,Real.sqrt_zero,mul_zero] using
    h.const_mul (2/(257*(1/(2:ℝ)^(7+S.sup id))))

end SynchronousBinary.IntervalWord
