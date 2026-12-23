import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Explicit clock columns on a finite direct sum of arbitrary complex Hilbert spaces. -/
noncomputable section
namespace SynchronousBinary.ClockCoordinates
open WithLp
variable {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Fiber (J : Type*) (H : Type*) := PiLp 2 (fun _ : J => H)
abbrev Space (I : Type*) (H : Type*) := Fiber (I ⊕ I) H

def coordinate {J : Type*} [Fintype J] (j : J) : Fiber J H →L[ℂ] H :=
  (ContinuousLinearMap.proj j).comp (PiLp.continuousLinearEquiv 2 ℂ (fun _ : J => H)).toContinuousLinearMap

def column (a b : I → ℝ) (π : I ≃ I) : Fiber I H →L[ℂ] Space I H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I ⊕ I => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Sum.elim
      (fun j => (a (π.symm j):ℂ) • coordinate (π.symm j))
      (fun i => (b i:ℂ) • coordinate i)))

def row (a b : I → ℝ) (π : I ≃ I) : Space I H →L[ℂ] Fiber I H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      (a i:ℂ) • coordinate (Sum.inl (π i))+(b i:ℂ) • coordinate (Sum.inr i))

def projection (a b : I → ℝ) (π : I ≃ I) : Space I H →L[ℂ] Space I H :=
  (column a b π).comp (row a b π)

def horizontal : Space I H →L[ℂ] Space I H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I ⊕ I => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Sum.elim
      (fun i => coordinate (Sum.inl i)) (fun _ => 0)))

/-- This is `A₀ + Y`: the same scalar level on both coordinates of each plane. -/
def levels (x : I → ℝ) : Space I H →L[ℂ] Space I H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I ⊕ I => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Sum.elim
      (fun i => (x i:ℂ) • coordinate (Sum.inl i))
      (fun i => (x i:ℂ) • coordinate (Sum.inr i))))

def s (x : ℝ) : ℝ := Real.sqrt ((1-x)/2)
def c (x : ℝ) : ℝ := Real.sqrt ((1+x)/2)
def rho (x : ℝ) : ℝ := (1-x)/(1+x)

def q (x : I → ℝ) (π : I ≃ I) : Space I H →L[ℂ] Space I H :=
  projection (fun i => s (x i)) (fun i => c (x i)) π

end SynchronousBinary.ClockCoordinates
