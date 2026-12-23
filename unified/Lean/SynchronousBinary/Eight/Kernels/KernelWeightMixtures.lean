import SynchronousBinary.Eight.Kernels.KernelConstrainedMoments
import SynchronousBinary.Eight.Kernels.KernelMixtureAlgebra
import SynchronousBinary.Eight.Compression.PositiveFinitePerturbation

noncomputable section
namespace SynchronousBinary.PeriodicKernel
open scoped BigOperators

/-- The paper's prescribed-pairing lemma, with explicit strictly positive convex weights. -/
theorem weight_mixtures (m : ℕ) (Q : Fin m → Fin m → ℝ) (hQ : ∀ i j, Q i j=Q j i) :
    ∃ (S : Finset ℕ) (a : Fin m → S → ℝ) (z c₀ α : ℝ),
      S.Nonempty ∧ (∀ l∈S, 3≤l) ∧ (∀ j l, 0<a j l) ∧ (∀ j, ∑ l, a j l=1) ∧
      0<z ∧ 0<α ∧ (∀ j, mixture S (a j) (fun x => 1+rho x)=z) ∧
      (∀ i j, kernelForm (mixture S (a i)) (mixture S (a j))/z^2=c₀+α*Q i j) := by
  classical
  obtain ⟨S, ν, hne, hS, hνS, hν1, hνρ, hνorth, hνQ⟩ := exists_constrained_kernel_moments m Q hQ
  choose c hc using fun j => orbitSpan_coefficients S (ν j) (hνS j)
  have hcard : 0<(Fintype.card S:ℝ) := by
    exact_mod_cast (show 0<Fintype.card S by simpa using Finset.card_pos.mpr hne)
  obtain ⟨θ, hθ, ha⟩ := exists_positive_finite_perturbation
    (fun _ : S => 1/(Fintype.card S:ℝ)) (fun _ => by positivity) c
  let a := fun j l => 1/(Fintype.card S:ℝ)+θ*c j l
  have hμ (j : Fin m) : mixture S (a j)=orbitMean S+θ • ν j := by
    rw [show a j=(fun l => 1/(Fintype.card S:ℝ)+θ*c j l) by rfl, mixture_perturbation]
    exact congrArg (fun η => orbitMean S+θ • η) (hc j)
  let z := orbitMean S (fun x => 1+rho x)
  have hz : 0<z := orbitMean_normalization_positive S hne hS
  refine ⟨S, a, z, kernelForm (orbitMean S) (orbitMean S)/z^2, θ^2/z^2,
    hne, hS, ha, ?_, hz, by positivity, ?_, ?_⟩
  · intro j
    rw [← mixture_one S hS, hμ]
    simp [hν1, orbitMean_one S hne hS]
  · intro j
    have hv : ν j (fun x => 1+rho x)=0 := by
      change ν j ((fun _ => 1)+rho)=0
      rw [map_add, hν1, hνρ, add_zero]
    rw [hμ]
    simp [hv, z]
  · intro i j
    have hrev : kernelForm (ν i) (orbitMean S)=0 := by
      have hmean : orbitMean S∈orbitSpan S := mixture_mem S (fun _ => 1/(Fintype.card S:ℝ))
      exact (kernelForm_orbitSpan_symmetric S (ν i) (orbitMean S) (hνS i) hmean).trans (hνorth i)
    rw [hμ i, hμ j]
    simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
      hνorth, hrev, hνQ, mul_zero, add_zero, zero_add]
    ring

end SynchronousBinary.PeriodicKernel
