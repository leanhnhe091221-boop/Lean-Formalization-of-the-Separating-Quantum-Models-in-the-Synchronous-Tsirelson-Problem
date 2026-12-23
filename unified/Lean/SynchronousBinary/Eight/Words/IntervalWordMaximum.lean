import SynchronousBinary.Eight.Words.IntervalWordPrimitive
import Mathlib.Analysis.SpecificLimits.Basic

/-! The actual maximum of all cyclic readings is the reading at the first
interval. It lies in [25/32,1] and tends to 23/28 with the stated exponential
error bound. -/
namespace SynchronousBinary.IntervalWord
open BinaryWord Filter
open scoped Topology

theorem word_rotation_le (m : ℕ) (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (R : ℕ) (hS : ∀ l∈S, 2≤l) (i : ℕ) (hi : i<(word m S p R).length) :
    periodicFraction ((word m S p R).rotate i)≤periodicFraction (word m S p R) := by
  by_cases hi0 : i=0
  · subst i
    simp
  · exact (word_unique_maximum m hm S p R hS i (by omega) hi).le

theorem word_maximum_bounds (m : ℕ) (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (R : ℕ) : 25/32≤periodicFraction (word m S p R) ∧ periodicFraction (word m S p R)≤1 := by
  refine ⟨?_,(periodicFraction_bounds _).2⟩
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨t,ht⟩ := word_first_prefix m S p R
    rw [ht]
    exact first_start_lower_bound R t

theorem word_maximum_error (m : ℕ) (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (R : ℕ) : |periodicFraction (word m S p R)-23/28|≤1/(2:ℝ)^(3+3*R) := by
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨t,ht⟩ := word_first_prefix m S p R
    rw [ht,List.append_assoc]
    exact markerPrefix_fraction_error R _

lemma marker_error_tendsto : Tendsto (fun R : ℕ => 1/(2:ℝ)^(3+3*R)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤1/8) (by norm_num : (1/8:ℝ)<1)
  have he (R : ℕ) : 1/(2:ℝ)^(3+3*R)=(1/8)*(1/8:ℝ)^R := by
    rw [pow_add,pow_mul,div_pow]
    norm_num
    ring
  simp_rw [he]
  simpa using h.const_mul (1/8:ℝ)

theorem word_maximum_limit (m : ℕ) (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ) :
    Tendsto (fun R : ℕ => periodicFraction (word m S p R)) atTop (𝓝 (23/28)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (word_maximum_error m hm S p) marker_error_tendsto

theorem nonmarker_normalized_gap (m : ℕ) (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (R : ℕ) (i : ℕ) (hi : NonmarkerHead ((word m S p R).rotate i)) :
    1/25≤1-periodicFraction ((word m S p R).rotate i)/periodicFraction (word m S p R) := by
  have hM := (word_maximum_bounds m hm S p R).1
  have hMpos : 0<periodicFraction (word m S p R) := by linarith
  have hu := hi.fraction_bound
  have hh : periodicFraction ((word m S p R).rotate i)/periodicFraction (word m S p R)≤24/25 := by
    apply (div_le_iff₀ hMpos).mpr
    linarith
  linarith

end SynchronousBinary.IntervalWord
