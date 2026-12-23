import SynchronousBinary.Eight.Kernels.DyadicKernelDefinitions
import Mathlib.LinearAlgebra.Pi

noncomputable section
namespace SynchronousBinary.PeriodicKernel
open scoped BigOperators

/-- Reciprocal of the paper's marker value `23/28`. -/
def u : ℝ := 28/23

def level (l : ℕ) : ℝ := u*(1/2:ℝ)^l

/-- The `j`th atom of the normalized orbit of `10^(l-1)`, with `j ≥ 1`. -/
def atom (l j : ℕ) : ℝ := u/(1-(1/2:ℝ)^l)*(1/2:ℝ)^j

/-- Integration against the sum of the `l` periodic atoms. -/
def orbitSum (l : ℕ) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ j ∈ Finset.range l, f (atom l (j+1))
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum]

/-- Integration against the uniform orbit measure `σ_l`. -/
def sigma (l : ℕ) : (ℝ → ℝ) →ₗ[ℝ] ℝ := (l:ℝ)⁻¹ • orbitSum l

/-- Integration against the signed measure `λ_l = l σ_l - (l-1) σ_(l-1)`. -/
def lambda (l : ℕ) : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
  (l:ℝ) • sigma l - ((l-1:ℕ):ℝ) • sigma (l-1)

def pairing (l h : ℕ) : ℝ :=
  lambda l (fun x => lambda h (fun y => weightKernel 256 x y))

end SynchronousBinary.PeriodicKernel
