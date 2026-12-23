import SynchronousBinary.Eight.Words.IntervalWordMeasureBounds
import SynchronousBinary.Eight.Words.IntervalWordWeakConvergence

/-! Uniform control for a family of tests with a common bound and Lipschitz
constant. This permits a second independent interval average. -/
namespace SynchronousBinary.IntervalWord
open Filter PeriodicKernel
open scoped Topology BigOperators

theorem exists_uniform_test_error {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 3≤l) (hp : ∀ j l, l∈S → 0≤p j l)
    (hsum : ∀ j, ∑ l∈S, p j l=1) (j : Fin m) (C L : ℝ) (hC : 0≤C) (hL : 0≤L) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ R (f : ℝ → ℝ),
      (∀ x∈Set.Icc (0:ℝ) 1, |f x|≤C) →
      (∀ x∈Set.Icc (0:ℝ) 1, ∀ y∈Set.Icc (0:ℝ) 1, |f x-f y|≤L*|x-y|) →
      |empiricalFunctional S p R j f-periodMixture S (p j) f|≤E R := by
  have hm : 0<m := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hpos : ∀ l∈S, 0<l := fun l hl => lt_of_lt_of_le (by norm_num) (hS l hl)
  let q := fun R l => ((repetitions (p j l) l R:ℝ)*l)/(interval S (p j) R (j.val == 0)).length
  let E := fun R : ℕ => C*((3*(R:ℝ)+7)/(interval S (p j) R (j.val == 0)).length)+
    L*(2*(S.card:ℝ)/(interval S (p j) R (j.val == 0)).length+2/(2:ℝ)^(3+3*R))+
    C*∑ l∈S, |q R l-p j l|
  have hcoeff : Tendsto (fun R => ∑ l∈S, |q R l-p j l|) atTop (𝓝 0) := by
    have ht := tendsto_finsetSum S (fun l hl =>
      ((period_block_interval_ratio S (p j) (j.val == 0) hpos (hp j) (hsum j) l hl).sub_const (p j l)).abs)
    simpa only [sub_self,abs_zero,Finset.sum_const_zero] using ht
  have hlin := linear_over_interval_tendsto_zero S (p j) (j.val == 0) hpos (hp j) (hsum j)
    3 7 (by norm_num) (by norm_num)
  have hconst := linear_over_interval_tendsto_zero S (p j) (j.val == 0) hpos (hp j) (hsum j)
    0 (2*(S.card:ℝ)) (by norm_num) (by positivity)
  simp only [zero_mul,zero_add] at hconst
  refine ⟨E,?_,?_⟩
  · convert ((hlin.const_mul C).add
      ((hconst.add (marker_error_tendsto.const_mul 2)).const_mul L)).add (hcoeff.const_mul C) using 1 <;>
      simp [E,div_eq_mul_inv]
  · intro R f hf hfl
    have he := empirical_test_error hm S p hS R j f 0 L C (by norm_num) hL hC hf
      (fun x hx y hy => by simpa only [zero_add] using hfl x hx y hy)
    simp only [add_zero] at he
    have hw : |(∑ l∈S, q R l*sigma l f)-periodMixture S (p j) f|≤C*∑ l∈S, |q R l-p j l| := by
      rw [periodMixture_apply,← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ l∈S, |q R l*sigma l f-p j l*sigma l f| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l∈S, |q R l-p j l| * C := Finset.sum_le_sum (fun l hl => by
          rw [← sub_mul,abs_mul]
          exact mul_le_mul_of_nonneg_left (sigma_abs_bound l (hS l hl) f C hf) (abs_nonneg _))
        _ = _ := by rw [← Finset.sum_mul,mul_comm]
    exact (abs_sub_le (empiricalFunctional S p R j f) (∑ l∈S, q R l*sigma l f)
      (periodMixture S (p j) f)).trans (add_le_add he hw)

end SynchronousBinary.IntervalWord
