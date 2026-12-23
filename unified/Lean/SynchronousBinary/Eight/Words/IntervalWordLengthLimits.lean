import SynchronousBinary.Eight.Words.IntervalWordLength
import Mathlib.Analysis.SpecificLimits.Basic

/-! Rounding gives the required limiting proportions for the actual finite
period blocks, including coefficients which are zero. -/
namespace SynchronousBinary.IntervalWord
open Filter
open scoped Topology BigOperators

lemma quadratic_ratio_limit (f : ℕ → ℝ) (a b c : ℝ)
    (hf : ∀ R, |f R-c*(R:ℝ)^2|≤a*(R:ℝ)+b) :
    Tendsto (fun R : ℕ => f R/(R:ℝ)^2) atTop (𝓝 c) := by
  have hi : Tendsto (fun R : ℕ => 1/(R:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hg : Tendsto (fun R : ℕ => a*(1/(R:ℝ))+b*(1/(R:ℝ))^2) atTop (𝓝 0) := by
    simpa using (hi.const_mul a).add ((hi.pow 2).const_mul b)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_ hg
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hr : (0:ℝ)<R := by exact_mod_cast (show 0<R by omega)
  have he : f R/(R:ℝ)^2-c=(f R-c*(R:ℝ)^2)/(R:ℝ)^2 := by
    field_simp
  rw [he,abs_div,abs_of_pos (sq_pos_of_pos hr)]
  calc
    _ ≤ (a*(R:ℝ)+b)/(R:ℝ)^2 := div_le_div_of_nonneg_right (hf R) (sq_nonneg _)
    _ = _ := by field_simp

theorem interval_length_ratio (S : Finset ℕ) (p : ℕ → ℝ) (first : Bool)
    (hS : ∀ l∈S, 0<l) (hp : ∀ l∈S, 0≤p l) (hsum : ∑ l∈S, p l=1) :
    Tendsto (fun R : ℕ => ((interval S p R first).length:ℝ)/(R:ℝ)^2) atTop (𝓝 1) := by
  apply quadratic_ratio_limit _ 3 (7+∑ l∈S, (l:ℝ)) 1
  intro R
  simpa only [one_mul,add_assoc] using interval_length_error S p R first hS hp hsum

theorem word_length_ratio (m : ℕ) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 0<l) (hp : ∀ j l, l∈S → 0≤p j l)
    (hsum : ∀ j, ∑ l∈S, p j l=1) :
    Tendsto (fun R : ℕ => ((word m S p R).length:ℝ)/(R:ℝ)^2) atTop (𝓝 (m:ℝ)) := by
  apply quadratic_ratio_limit _ (3*m) ((m:ℝ)*(7+∑ l∈S, (l:ℝ))) m
  intro R
  convert word_length_error m S p R hS hp hsum using 1
  ring

theorem period_block_length_ratio (p : ℝ) (l : ℕ) (hp : 0≤p) (hl : 0<l) :
    Tendsto (fun R : ℕ => ((repetitions p l R:ℝ)*l)/(R:ℝ)^2) atTop (𝓝 p) := by
  apply quadratic_ratio_limit _ 0 l p
  intro R
  obtain ⟨hlo,hhi⟩ := repetitions_error p l R hp hl
  rw [abs_of_nonpos (by nlinarith : (repetitions p l R:ℝ)*l-p*(R:ℝ)^2≤0)]
  nlinarith

theorem period_block_interval_ratio (S : Finset ℕ) (p : ℕ → ℝ) (first : Bool)
    (hS : ∀ l∈S, 0<l) (hp : ∀ l∈S, 0≤p l) (hsum : ∑ l∈S, p l=1)
    (l : ℕ) (hl : l∈S) :
    Tendsto (fun R : ℕ => ((repetitions (p l) l R:ℝ)*l)/(interval S p R first).length)
      atTop (𝓝 (p l)) := by
  have ht := (period_block_length_ratio (p l) l (hp l hl) (hS l hl)).div
    (interval_length_ratio S p first hS hp hsum) (by norm_num : (1:ℝ)≠0)
  simp only [div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hr : (R:ℝ)≠0 := by exact_mod_cast (show R≠0 by omega)
  simp only [Pi.div_apply]
  field_simp

end SynchronousBinary.IntervalWord
