import SynchronousBinary.Eight.Kernels.PeriodicKernelDefinitions
import Mathlib.Tactic

noncomputable section
namespace SynchronousBinary.PeriodicKernel
open scoped BigOperators

theorem half_pow_bounds (l : ℕ) (hl : 3≤l) :
    0<(1/2:ℝ)^l ∧ (1/2:ℝ)^l≤1/8 := by
  constructor
  · positivity
  · calc
      (1/2:ℝ)^l ≤ (1/2:ℝ)^3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
      _ = 1/8 := by norm_num

theorem atom_bounds (l j : ℕ) (hl : 3≤l) (hj : 1≤j) :
    0<atom l j ∧ atom l j≤1 := by
  have hlb := half_pow_bounds l hl
  have hjb : (1/2:ℝ)^j≤1/2 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)≤1) hj
  have hd : 0<1-(1/2:ℝ)^l := by linarith
  unfold atom u
  constructor
  · positivity
  · rw [div_mul_eq_mul_div]
    apply (div_le_one hd).2
    nlinarith

theorem level_bounds (l : ℕ) (hl : 3≤l) : 0<level l ∧ level l≤1 := by
  have hb := half_pow_bounds l hl
  unfold level u
  constructor
  · positivity
  · nlinarith

theorem sigma_apply (l : ℕ) (f : ℝ → ℝ) :
    sigma l f = (1/(l:ℝ))*(∑ j ∈ Finset.range l, f (atom l (j+1))) := by
  simp [sigma, orbitSum, smul_eq_mul]

theorem sigma_one (l : ℕ) (hl : 0<l) : sigma l (fun _ => 1)=1 := by
  have hn : (l:ℝ)≠0 := by exact_mod_cast hl.ne'
  simp [sigma_apply, hn]

theorem sigma_nonnegative (l : ℕ) (hl : 3≤l) (f : ℝ → ℝ)
    (hf : ∀ x, 0<x → x≤1 → 0≤f x) : 0≤sigma l f := by
  rw [sigma_apply]
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro j _
  exact hf _ (atom_bounds l (j+1) hl (by omega)).1
    (atom_bounds l (j+1) hl (by omega)).2

theorem atom_inverse (l j : ℕ) (hl : 3≤l) :
    1/atom l j=(1-(1/2:ℝ)^l)/(u*(1/2:ℝ)^j) := by
  have hd : 1-(1/2:ℝ)^l ≠ 0 := by have := (half_pow_bounds l hl).2; linarith
  unfold atom u
  field_simp

theorem adjacent_atom_inverse_bound (l j : ℕ) (hl : 4≤l) (hj : j≤l) :
    |1/atom l j-1/atom (l-1) j|≤1 := by
  rw [atom_inverse l j (by omega), atom_inverse (l-1) j (by omega)]
  have he : (1/2:ℝ)^(l-1)=2*(1/2:ℝ)^l := by
    conv_rhs => rw [show l=(l-1)+1 by omega, pow_succ]
    ring
  have hq : (1/2:ℝ)^l≤(1/2:ℝ)^j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  rw [he, show (1-(1/2:ℝ)^l)/(u*(1/2:ℝ)^j)-
      (1-2*(1/2:ℝ)^l)/(u*(1/2:ℝ)^j)=
      (1/2:ℝ)^l/(u*(1/2:ℝ)^j) by ring,
    abs_of_nonneg (by unfold u; positivity)]
  apply (div_le_one (by unfold u; positivity)).2
  unfold u
  nlinarith [show 0<(1/2:ℝ)^j by positivity]

theorem extra_atom_inverse_bound (l : ℕ) (hl : 3≤l) :
    |1/atom l l-1/level l|≤1 := by
  rw [atom_inverse l l hl]
  unfold level
  have he : (1-(1/2:ℝ)^l)/(u*(1/2:ℝ)^l)-1/(u*(1/2:ℝ)^l)= -1/u := by
    unfold u
    field_simp
    ring
  rw [he]
  norm_num [u]

theorem lambda_eq_difference (l : ℕ) (hl : 2≤l) :
    lambda l=orbitSum l-orbitSum (l-1) := by
  have h₁ : (l:ℝ) ≠ 0 := by exact_mod_cast (show l≠0 by omega)
  have h₂ : ((l-1:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show l-1≠0 by omega)
  simp [lambda, sigma, smul_smul, h₁, h₂]

theorem lambda_apply_decomposition (l : ℕ) (hl : 2≤l) (f : ℝ → ℝ) :
    lambda l f = f (atom l l)+∑ j ∈ Finset.range (l-1),
      (f (atom l (j+1))-f (atom (l-1) (j+1))) := by
  rw [lambda_eq_difference l hl]
  change (∑ j ∈ Finset.range l, f (atom l (j+1)))-
    (∑ j ∈ Finset.range (l-1), f (atom (l-1) (j+1)))=_
  conv_lhs => lhs; rw [show l=(l-1)+1 by omega, Finset.sum_range_succ]
  simp only [Nat.sub_add_cancel (show 1≤l by omega), Finset.sum_sub_distrib]
  ring

end SynchronousBinary.PeriodicKernel
