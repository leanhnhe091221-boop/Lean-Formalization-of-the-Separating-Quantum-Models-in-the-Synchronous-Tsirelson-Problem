import SynchronousBinary.Eight.Words.IntervalWordMeasureDefinitions
import SynchronousBinary.Eight.Words.IntervalWordTestBounds
import SynchronousBinary.Eight.Kernels.KernelMixtureAlgebra

namespace SynchronousBinary.IntervalWord
open PeriodicKernel
open scoped BigOperators

theorem empiricalFunctional_apply {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (R : ℕ) (j : Fin m) (f : ℝ → ℝ) : empiricalFunctional S p R j f=empirical S p R j f := rfl

theorem periodMixture_apply (S : Finset ℕ) (p : ℕ → ℝ) (f : ℝ → ℝ) :
    periodMixture S p f=∑ l∈S, p l*sigma l f := by
  simp [periodMixture,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem empirical_abs_bound {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ) (j : Fin m) (f : ℝ → ℝ) (C : ℝ)
    (hf : ∀ x∈Set.Icc (0:ℝ) 1, |f x|≤C) : |empiricalFunctional S p R j f|≤C := by
  have hm : 0<m := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hN : (0:ℝ)<(interval S (p j) R (j.val == 0)).length := by
    exact_mod_cast interval_length_pos S (p j) R (j.val == 0)
  change |empirical S p R j f|≤C
  rw [empirical,abs_div,abs_of_pos hN,div_le_iff₀ hN]
  calc
    _ ≤ ∑ i∈Finset.range (interval S (p j) R (j.val == 0)).length,
        |f (normalizedRead S p R (start S p R j+i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i∈Finset.range (interval S (p j) R (j.val == 0)).length, C :=
      Finset.sum_le_sum (fun i _ => hf _ (normalizedRead_bounds hm S p hS R _))
    _ = _ := by simp [mul_comm]

theorem sigma_abs_bound (l : ℕ) (hl : 3≤l) (f : ℝ → ℝ) (C : ℝ)
    (hf : ∀ x∈Set.Icc (0:ℝ) 1, |f x|≤C) : |sigma l f|≤C := by
  have hlr : (0:ℝ)<l := by exact_mod_cast (show 0<l by omega)
  rw [sigma_apply,abs_mul,abs_of_pos (by positivity : (0:ℝ)<1/l)]
  have hs : |∑ i∈Finset.range l, f (atom l (i+1))|≤(l:ℝ)*C := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i∈Finset.range l, C := Finset.sum_le_sum (fun i _ =>
        hf _ ⟨(atom_bounds l (i+1) hl (by omega)).1.le,(atom_bounds l (i+1) hl (by omega)).2⟩)
      _ = _ := by simp
  calc
    _ ≤ (1/(l:ℝ))*((l:ℝ)*C) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = C := by field_simp

theorem periodMixture_abs_bound (S : Finset ℕ) (p : ℕ → ℝ)
    (hS : ∀ l∈S, 3≤l) (hp : ∀ l∈S, 0≤p l) (hsum : ∑ l∈S, p l=1)
    (f : ℝ → ℝ) (C : ℝ) (hf : ∀ x∈Set.Icc (0:ℝ) 1, |f x|≤C) :
    |periodMixture S p f|≤C := by
  rw [periodMixture_apply]
  calc
    _ ≤ ∑ l∈S, |p l*sigma l f| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l∈S, p l*C := Finset.sum_le_sum (fun l hl => by
      rw [abs_mul,abs_of_nonneg (hp l hl)]
      exact mul_le_mul_of_nonneg_left (sigma_abs_bound l (hS l hl) f C hf) (hp l hl))
    _ = C := by rw [← Finset.sum_mul,hsum,one_mul]

theorem empirical_one {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) (j : Fin m) :
    empiricalFunctional S p R j (fun _ => 1)=1 := by
  have hn : ((interval S (p j) R (j.val == 0)).length:ℝ)≠0 := by
    exact_mod_cast (interval_length_pos S (p j) R (j.val == 0)).ne'
  change empirical S p R j (fun _ => 1)=1
  simp [empirical,hn]

theorem periodMixture_one (S : Finset ℕ) (p : ℕ → ℝ)
    (hS : ∀ l∈S, 3≤l) (hsum : ∑ l∈S, p l=1) : periodMixture S p (fun _ => 1)=1 := by
  rw [periodMixture_apply]
  calc
    _ = ∑ l∈S, p l := Finset.sum_congr rfl (fun l hl => by
      rw [sigma_one l (by have := hS l hl; omega),mul_one])
    _ = 1 := hsum

end SynchronousBinary.IntervalWord
