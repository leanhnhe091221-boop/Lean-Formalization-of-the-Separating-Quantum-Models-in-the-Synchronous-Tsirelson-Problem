import SynchronousBinary.Eight.Kernels.KernelInertia
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
namespace SynchronousBinary.PeriodicKernel
open scoped BigOperators

instance orbitSpan_finite (S : Finset ℕ) : FiniteDimensional ℝ (orbitSpan S) :=
  FiniteDimensional.span_of_finite ℝ (S.finite_toSet.image sigma)

theorem orbitSpan_coefficients (S : Finset ℕ) (μ : AtomicFunctional) (hμ : μ∈orbitSpan S) :
    ∃ c : S → ℝ, ∑ l, c l • sigma l=μ :=
  (Submodule.mem_span_image_finset_iff_exists_fun ℝ (v := sigma)).mp hμ

theorem kernelForm_sigma_symmetric (l h : ℕ) :
    kernelForm (sigma l) (sigma h)=kernelForm (sigma h) (sigma l) := by
  simp only [sigma, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
  have he : kernelForm (orbitSum l) (orbitSum h)=kernelForm (orbitSum h) (orbitSum l) := by
    change (∑ i ∈ Finset.range l, ∑ j ∈ Finset.range h,
      weightKernel 256 (atom l (i+1)) (atom h (j+1)))=_
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    exact weightKernel_symmetric _ _ _
  rw [he]
  ring

theorem kernelForm_orbitSpan_symmetric (S : Finset ℕ) (μ ν : AtomicFunctional)
    (hμ : μ∈orbitSpan S) (hν : ν∈orbitSpan S) : kernelForm μ ν=kernelForm ν μ := by
  induction hμ, hν using Submodule.span_induction₂ with
  | mem_mem μ ν hμ hν =>
    obtain ⟨l, _, rfl⟩ := hμ
    obtain ⟨h, _, rfl⟩ := hν
    exact kernelForm_sigma_symmetric l h
  | zero_left => simp
  | zero_right => simp
  | add_left x y z _ _ _ hx hy =>
    simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right, hx, hy]
  | add_right x y z _ _ _ hy hz =>
    simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right, hy, hz]
  | smul_left a x y _ _ h =>
    simp only [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, h]
  | smul_right a x y _ _ h =>
    simp only [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, h]

end SynchronousBinary.PeriodicKernel
