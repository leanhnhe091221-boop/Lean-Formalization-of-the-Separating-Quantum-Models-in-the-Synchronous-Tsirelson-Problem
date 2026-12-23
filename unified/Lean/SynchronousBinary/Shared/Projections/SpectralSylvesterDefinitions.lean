import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Explicit finite-spectral operators and the cross-sign Sylvester generator. -/
noncomputable section
namespace SynchronousBinary.FiniteSpectral
open scoped BigOperators
variable {A I : Type*} [CStarAlgebra A] [Fintype I]

def operator (e : I → A) (ν : I → ℝ) : A := ∑ i, ν i • e i

def positiveProjection (e : I → A) (ν : I → ℝ) : A := ∑ i with 0<ν i, e i

def negativeProjection (e : I → A) (ν : I → ℝ) : A := ∑ i with ν i<0, e i

def sylvester (e : I → A) (ν : I → ℝ) (U : A) : A :=
  ∑ i with 0<ν i, ∑ j with ν j<0,
    (ν i-ν j)⁻¹ • (e i*U*e j-e j*U*e i)

def sylvesterBound (ν : I → ℝ) : ℝ :=
  2*∑ i with 0<ν i, ∑ j with ν j<0, (ν i-ν j)⁻¹

def diagonalPart (E U : A) : A := E*U*E+(1-E)*U*(1-E)

def crossPart (E U : A) : A := E*U*(1-E)+(1-E)*U*E

def normalFormBound (ν : I → ℝ) : ℝ :=
  8*(sylvesterBound ν)^3*(∑ i, |ν i|)+4*(sylvesterBound ν)^2+
    (64*(sylvesterBound ν)^4*(∑ i, |ν i|)+16*(sylvesterBound ν)^2+56*(sylvesterBound ν)^3)

end SynchronousBinary.FiniteSpectral
