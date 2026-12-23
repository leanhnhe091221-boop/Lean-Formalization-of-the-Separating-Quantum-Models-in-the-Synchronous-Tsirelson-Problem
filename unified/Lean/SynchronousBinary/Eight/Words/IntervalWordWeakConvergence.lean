import SynchronousBinary.Eight.Words.IntervalWordTestEstimate
import SynchronousBinary.Eight.Words.IntervalWordLengthLimits
import SynchronousBinary.Eight.Compression.ContinuousTestEstimate

/-! Weak convergence of the actual normalized cyclic readings on each
prescribed interval, tested against every continuous function on [0,1]. -/
namespace SynchronousBinary.IntervalWord
open Filter
open scoped Topology BigOperators

lemma linear_over_interval_tendsto_zero (S : Finset ℕ) (p : ℕ → ℝ) (first : Bool)
    (hS : ∀ l∈S, 0<l) (hp : ∀ l∈S, 0≤p l) (hsum : ∑ l∈S, p l=1)
    (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    Tendsto (fun R : ℕ => (a*(R:ℝ)+b)/(interval S p R first).length) atTop (𝓝 0) := by
  have hnum := quadratic_ratio_limit (fun R : ℕ => a*(R:ℝ)+b) a b 0 (fun R => by
    simp only [zero_mul,sub_zero,abs_of_nonneg (by positivity : 0≤a*(R:ℝ)+b)]
    exact le_rfl)
  have ht := hnum.div (interval_length_ratio S p first hS hp hsum) (by norm_num : (1:ℝ)≠0)
  simp only [zero_div] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hr : (R:ℝ)≠0 := by exact_mod_cast (show R≠0 by omega)
  simp only [Pi.div_apply]
  field_simp

theorem empirical_tendsto {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 3≤l) (hp : ∀ j l, l∈S → 0≤p j l)
    (hsum : ∀ j, ∑ l∈S, p j l=1) (j : Fin m) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    Tendsto (fun R : ℕ => empirical S p R j f) atTop
      (𝓝 (∑ l∈S, p j l*PeriodicKernel.sigma l f)) := by
  have hm : 0<m := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hpos : ∀ l∈S, 0<l := fun l hl => lt_of_lt_of_le (by norm_num) (hS l hl)
  let T := fun R : ℕ => ∑ l∈S,
    (((repetitions (p j l) l R:ℝ)*l)/(interval S (p j) R (j.val == 0)).length)*PeriodicKernel.sigma l f
  have hT : Tendsto T atTop (𝓝 (∑ l∈S, p j l*PeriodicKernel.sigma l f)) := by
    apply tendsto_finsetSum
    intro l hl
    exact (period_block_interval_ratio S (p j) (j.val == 0) hpos (hp j) (hsum j) l hl).mul_const _
  have hdiff : Tendsto (fun R : ℕ => empirical S p R j f-T R) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have hC0 : 0≤C := (norm_nonneg _).trans (hC 0 ⟨le_rfl,by norm_num⟩)
    obtain ⟨L,hL,hfL⟩ := continuous_test_estimate f hf (ε/2) (by linarith)
    have hlin := linear_over_interval_tendsto_zero S (p j) (j.val == 0) hpos (hp j) (hsum j)
      3 7 (by norm_num) (by norm_num)
    have hconst := linear_over_interval_tendsto_zero S (p j) (j.val == 0) hpos (hp j) (hsum j)
      0 (2*(S.card:ℝ)) (by norm_num) (by positivity)
    simp only [zero_mul,zero_add] at hconst
    have herr : Tendsto (fun R : ℕ => C*((3*(R:ℝ)+7)/(interval S (p j) R (j.val == 0)).length)+
        L*(2*(S.card:ℝ)/(interval S (p j) R (j.val == 0)).length+2/(2:ℝ)^(3+3*R))) atTop (𝓝 0) := by
      convert (hlin.const_mul C).add ((hconst.add (marker_error_tendsto.const_mul 2)).const_mul L) using 1 <;>
        simp [div_eq_mul_inv]
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp herr (ε/2) (by linarith)
    refine ⟨N,fun R hR => ?_⟩
    have he := empirical_test_error hm S p hS R j f (ε/2) L C (by linarith) hL hC0
      (fun x hx => by simpa only [Real.norm_eq_abs] using hC x hx) hfL
    have hh := hN R hR
    simp only [Real.dist_eq,sub_zero] at hh ⊢
    have hab := le_abs_self (C*((3*(R:ℝ)+7)/(interval S (p j) R (j.val == 0)).length)+
      L*(2*(S.card:ℝ)/(interval S (p j) R (j.val == 0)).length+2/(2:ℝ)^(3+3*R)))
    change |empirical S p R j f-T R|≤_ at he
    linarith
  have ht := hdiff.add hT
  simpa only [sub_add_cancel,zero_add] using ht

end SynchronousBinary.IntervalWord
