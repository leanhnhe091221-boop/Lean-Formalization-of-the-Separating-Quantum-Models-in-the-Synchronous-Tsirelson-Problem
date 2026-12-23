import SynchronousBinary.Definitions.Tables
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

/-! Actual binary projection strategies on a common Hilbert space. -/
noncomputable section
namespace SynchronousBinary.CommutingStrategy
open scoped ComplexOrder

def outcome {A : Type*} [Ring A] (P : A) (a : Bool) : A := if a then P else 1-P

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def vectorState (Ω : H) : (H →L[ℂ] H) →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    ((innerSL ℂ Ω).comp (ContinuousLinearMap.apply ℂ H Ω)).toLinearMap
    (fun T hT => (ContinuousLinearMap.nonneg_iff_isPositive T).mp hT |>.inner_nonneg_right Ω)

def table (E F : ι → H →L[ℂ] H) (Ω : H) : Table ι :=
  fun i j a b => (inner ℂ Ω ((outcome (E i) a*outcome (F j) b) Ω)).re

end SynchronousBinary.CommutingStrategy
