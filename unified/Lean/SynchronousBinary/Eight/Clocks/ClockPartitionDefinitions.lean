import SynchronousBinary.Eight.Kernels.Weights
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! The actual normalized interval columns and the diagonal spectral quadratic form.
A map to block labels represents the partition; no ordering of the blocks is needed here. -/
noncomputable section
namespace SynchronousBinary.ClockPartition
open Matrix
open scoped ComplexOrder
variable {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def mass (p : I → J) (x : I → ℝ) (j : J) : ℝ :=
  ∑ i with p i=j, (1+SynchronousBinary.rho (x i))

def scale (p : I → J) (x : I → ℝ) (j : J) : ℝ := (Real.sqrt (mass p x j))⁻¹

def coefficient (p : I → J) (x : I → ℝ) : I ⊕ I → ℝ :=
  Sum.elim (fun i => scale p x (p i))
    (fun i => -Real.sqrt (SynchronousBinary.rho (x i))*scale p x (p i))

def columns [CStarAlgebra A] (p : I → J) (x : I → ℝ) : Matrix (I ⊕ I) J A :=
  fun i j => if Sum.elim p p i=j then (coefficient p x i:ℂ) • (1:A) else 0

def compression [CStarAlgebra A] (p : I → J) (x : I → ℝ) (g : Matrix J J A) :
    Matrix (I ⊕ I) (I ⊕ I) A := columns p x*g*(columns p x)ᴴ

def quadratic [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (γ : ℝ) (x : I → ℝ) (U : Matrix (I ⊕ I) (I ⊕ I) A) : ℝ :=
  ∑ i, ∑ k, (τ (star (U (Sum.inl i) (Sum.inr k))*U (Sum.inl i) (Sum.inr k))).re /
    (γ*x i+x k)

def weight (p : I → J) (x : I → ℝ) (γ : ℝ) (j l : J) : ℝ :=
  (∑ i with p i=j, ∑ k with p k=l, SynchronousBinary.weightKernel γ (x i) (x k)) /
    (mass p x j*mass p x l)

end SynchronousBinary.ClockPartition
