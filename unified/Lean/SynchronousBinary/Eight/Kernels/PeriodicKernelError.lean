import SynchronousBinary.Eight.Kernels.PeriodicKernelAtoms
import SynchronousBinary.Eight.Kernels.WeightKernelPerturbation

noncomputable section
namespace SynchronousBinary.PeriodicKernel
open scoped BigOperators

theorem lambda_constant (l : ℕ) (hl : 2≤l) (c : ℝ) : lambda l (fun _ => c)=c := by
  rw [lambda_eq_difference l hl]
  simp [orbitSum, Nat.cast_sub (show 1≤l by omega)]
  ring

theorem lambda_commute (l h : ℕ) (hl : 2≤l) (hh : 2≤h) (f : ℝ → ℝ → ℝ) :
    lambda l (fun x => lambda h (f x)) =
      lambda h (fun y => lambda l (fun x => f x y)) := by
  have hs (k n : ℕ) :
      (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range n, f (atom k (i+1)) (atom n (j+1))) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range k, f (atom k (i+1)) (atom n (j+1)) :=
    Finset.sum_comm
  simp only [lambda_eq_difference l hl, lambda_eq_difference h hh, LinearMap.sub_apply,
    orbitSum, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_sub_distrib]
  rw [hs l h, hs l (h-1), hs (l-1) h, hs (l-1) (h-1)]
  ring

theorem lambda_abs_bound (l : ℕ) (hl : 4≤l) (C : ℝ) (hC : 0≤C)
    (f : ℝ → ℝ) (hf : ∀ x, 0<x → x≤1 → |f x|≤C) :
    |lambda l f|≤2*(l:ℝ)*C := by
  have hs (k : ℕ) (hk : 3≤k) : |orbitSum k f|≤(k:ℝ)*C := by
    change |∑ j ∈ Finset.range k, f (atom k (j+1))|≤_
    calc
      _ ≤ ∑ j ∈ Finset.range k, |f (atom k (j+1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range k, C := Finset.sum_le_sum fun j _ =>
        hf _ (atom_bounds k (j+1) hk (by omega)).1 (atom_bounds k (j+1) hk (by omega)).2
      _ = (k:ℝ)*C := by simp
  rw [lambda_eq_difference l (by omega), LinearMap.sub_apply]
  calc
    _ ≤ |orbitSum l f|+|orbitSum (l-1) f| := abs_sub _ _
    _ ≤ (l:ℝ)*C+((l-1:ℕ):ℝ)*C := add_le_add (hs l (by omega)) (hs (l-1) (by omega))
    _ ≤ 2*(l:ℝ)*C := by
      have hn : ((l-1:ℕ):ℝ)≤(l:ℝ) := by exact_mod_cast Nat.sub_le l 1
      nlinarith

theorem lambda_kernel_error (l : ℕ) (hl : 4≤l) (y : ℝ) (hy : 0<y) (hy1 : y≤1) :
    |lambda l (fun x => weightKernel 256 x y)-weightKernel 256 (level l) y|≤2*(l:ℝ) := by
  have hlast : |weightKernel 256 (atom l l) y-weightKernel 256 (level l) y|≤2 := by
    exact (weightKernel_reciprocal_bound _ _ y
      (atom_bounds l l (by omega) (by omega)).1 (atom_bounds l l (by omega) (by omega)).2
      (level_bounds l (by omega)).1 (level_bounds l (by omega)).2 hy hy1).trans
      (by linarith [extra_atom_inverse_bound l (by omega)])
  have heach (j : ℕ) (hj : j ∈ Finset.range (l-1)) :
      |weightKernel 256 (atom l (j+1)) y-weightKernel 256 (atom (l-1) (j+1)) y|≤2 := by
    have hjl : j+1≤l := by have := Finset.mem_range.mp hj; omega
    exact (weightKernel_reciprocal_bound _ _ y
      (atom_bounds l (j+1) (by omega) (by omega)).1 (atom_bounds l (j+1) (by omega) (by omega)).2
      (atom_bounds (l-1) (j+1) (by omega) (by omega)).1
      (atom_bounds (l-1) (j+1) (by omega) (by omega)).2 hy hy1).trans
      (by linarith [adjacent_atom_inverse_bound l (j+1) hl hjl])
  rw [lambda_apply_decomposition l (by omega)]
  rw [show weightKernel 256 (atom l l) y+
      (∑ j ∈ Finset.range (l-1), (weightKernel 256 (atom l (j+1)) y-
        weightKernel 256 (atom (l-1) (j+1)) y))-weightKernel 256 (level l) y=
      (weightKernel 256 (atom l l) y-weightKernel 256 (level l) y)+
      ∑ j ∈ Finset.range (l-1), (weightKernel 256 (atom l (j+1)) y-
        weightKernel 256 (atom (l-1) (j+1)) y) by ring]
  apply (abs_add_le _ _).trans
  have hs := (Finset.abs_sum_le_sum_abs
    (fun j => weightKernel 256 (atom l (j+1)) y-weightKernel 256 (atom (l-1) (j+1)) y)
    (Finset.range (l-1))).trans (Finset.sum_le_sum heach)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  rw [Nat.cast_sub (show 1≤l by omega), Nat.cast_one] at hs
  linarith

/-- A polynomial error bound suffices after the exponential normalization. -/
theorem pairing_error (l h : ℕ) (hl : 4≤l) (hh : 4≤h) :
    |pairing l h-weightKernel 256 (level l) (level h)|≤6*(l:ℝ)*(h:ℝ) := by
  let F := fun y => lambda l (fun x => weightKernel 256 x y)
  let G := fun y => weightKernel 256 (level l) y
  have hF : pairing l h=lambda h F := lambda_commute l h (by omega) (by omega) _
  have h₁ : |lambda h (F-G)|≤2*(h:ℝ)*(2*(l:ℝ)) :=
    lambda_abs_bound h hh _ (by positivity) _ fun y hy hy1 => lambda_kernel_error l hl y hy hy1
  have h₂ : |lambda h G-weightKernel 256 (level l) (level h)|≤2*(h:ℝ) := by
    simpa only [G, weightKernel_symmetric] using
      lambda_kernel_error h hh (level l) (level_bounds l (by omega)).1 (level_bounds l (by omega)).2
  rw [hF]
  have he : lambda h F-weightKernel 256 (level l) (level h)=
      lambda h (F-G)+(lambda h G-weightKernel 256 (level l) (level h)) := by
    rw [map_sub]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  have hlr : 1≤(l:ℝ) := by exact_mod_cast (show 1≤l by omega)
  nlinarith [mul_le_mul_of_nonneg_right hlr (show 0≤(h:ℝ) by positivity)]

end SynchronousBinary.PeriodicKernel
