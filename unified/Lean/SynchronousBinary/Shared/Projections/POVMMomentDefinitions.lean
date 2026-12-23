import SynchronousBinary.Definitions.Tables
import Mathlib.Analysis.Matrix.Order

/-! Actual normalized moments of finite matrix POVMs and their closure. -/
noncomputable section
namespace SynchronousBinary
open scoped MatrixOrder

def MatrixPOVMRealizable {I : Type*} [Fintype I] (m : Moments I) : Prop :=
  ∃ d : ℕ, 0<d ∧ ∃ A : I → Matrix (Fin d) (Fin d) ℂ,
    (∀ i, 0 ≤ A i) ∧ (∑ i, A i)=1 ∧ m=matrixMoments A

def MatrixPOVMApproximable {I : Type*} [Fintype I] (m : Moments I) : Prop :=
  m ∈ closure {x : Moments I | MatrixPOVMRealizable x}

end SynchronousBinary
