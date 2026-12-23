import SynchronousBinary.Eight.Kernels.KernelMixtureDefinitions
import SynchronousBinary.Eight.Kernels.KernelOrbitSpan

noncomputable section
namespace SynchronousBinary.PeriodicKernel
open scoped BigOperators

theorem mixture_apply (S : Finset ℕ) (a : S → ℝ) (f : ℝ → ℝ) :
    mixture S a f=∑ l, a l*sigma l f := by
  simp [mixture, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

theorem mixture_mem (S : Finset ℕ) (a : S → ℝ) : mixture S a∈orbitSpan S := by
  apply (orbitSpan S).sum_mem
  intro l _
  exact (orbitSpan S).smul_mem _ (Submodule.subset_span ⟨l, l.property, rfl⟩)

theorem mixture_one (S : Finset ℕ) (hS : ∀ l∈S, 3≤l) (a : S → ℝ) :
    mixture S a (fun _ => 1)=∑ l, a l := by
  rw [mixture_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [sigma_one l (by have := hS l l.property; omega), mul_one]

theorem orbitMean_one (S : Finset ℕ) (hne : S.Nonempty) (hS : ∀ l∈S, 3≤l) :
    orbitMean S (fun _ => 1)=1 := by
  have hn : (Fintype.card S:ℝ)≠0 := by
    exact_mod_cast (show Fintype.card S≠0 by simpa using (Finset.card_pos.mpr hne).ne')
  rw [orbitMean, mixture_one S hS]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div] using mul_inv_cancel₀ hn

theorem orbitMean_normalization_positive (S : Finset ℕ) (hne : S.Nonempty)
    (hS : ∀ l∈S, 3≤l) : 0<orbitMean S (fun x => 1+rho x) := by
  have hρ : 0≤orbitMean S rho := by
    rw [orbitMean, mixture_apply]
    apply Finset.sum_nonneg
    intro l _
    apply mul_nonneg (by positivity)
    exact sigma_nonnegative l (hS l l.property) rho
      (fun x hx hx1 => (rho_bounds x hx.le hx1).1)
  change 0<orbitMean S ((fun _ => 1)+rho)
  rw [map_add, orbitMean_one S hne hS]
  linarith

theorem mixture_perturbation (S : Finset ℕ) (c : S → ℝ) (θ : ℝ) :
    mixture S (fun l => 1/(Fintype.card S:ℝ)+θ*c l)=orbitMean S+θ • mixture S c := by
  simp [mixture, orbitMean, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

end SynchronousBinary.PeriodicKernel
