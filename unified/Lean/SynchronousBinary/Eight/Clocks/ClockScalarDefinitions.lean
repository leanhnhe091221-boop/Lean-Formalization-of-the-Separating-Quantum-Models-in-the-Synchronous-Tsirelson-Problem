import SynchronousBinary.Definitions.Tables
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Explicit scalar matrices of the six-projection clock. The permutation sends
each column label to its horizontal coordinate (the cyclic predecessor). -/
noncomputable section
namespace SynchronousBinary.ClockScalar
variable {I : Type*} [Fintype I] [DecidableEq I]

def digit (e : Bool) : ℂ := if e then 1 else 0

def plane (π : I ≃ I) (a b c d : I → ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℂ
  | .inl i, .inl j => if i=j then a (π.symm i) else 0
  | .inl i, .inr j => if i=π j then b j else 0
  | .inr i, .inl j => if π i=j then c i else 0
  | .inr i, .inr j => if i=j then d i else 0

def c (x : ℝ) : ℂ := Real.sqrt ((1+x)/2)
def s (x : ℝ) : ℂ := Real.sqrt ((1-x)/2)

def p (x : I → ℝ) (π : I ≃ I) :=
  plane π (fun i => c (x i)^2) (fun i => c (x i)*s (x i))
    (fun i => c (x i)*s (x i)) (fun i => s (x i)^2)
def q (x : I → ℝ) (π : I ≃ I) :=
  plane π (fun i => s (x i)^2) (fun i => c (x i)*s (x i))
    (fun i => c (x i)*s (x i)) (fun i => c (x i)^2)
def A (x : I → ℝ) (π : I ≃ I) :=
  plane π (fun i => (x i : ℂ)) 0 0 0
def Y (x : I → ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.diagonal (Sum.elim (fun _ => 0) (fun i => (x i : ℂ)))
def B (e : I → Bool) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.diagonal (Sum.elim (fun i => digit (e i)) (fun _ => 0))
def endpoint (i₀ : I) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.diagonal (fun j => if j=Sum.inr i₀ then 1 else 0)

/-- The isometry carrying the horizontal coordinate `π i` to the `q` column. -/
def J (x : I → ℝ) (π : I ≃ I) : Matrix (I ⊕ I) I ℂ
  | .inl i, j => if i=j then s (x (π.symm j)) else 0
  | .inr i, j => if π i=j then c (x i) else 0

def Z (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (i₀ : I) :=
  J x π * Matrix.diagonal (fun i => digit (e i)) * (J x π).conjTranspose + endpoint i₀

def trace (M : Matrix (I ⊕ I) (I ⊕ I) ℂ) : ℂ :=
  Matrix.trace M / (2*Fintype.card I : ℂ)

end SynchronousBinary.ClockScalar
