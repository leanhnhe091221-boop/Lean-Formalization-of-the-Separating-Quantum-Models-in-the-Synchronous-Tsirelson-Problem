import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! Concrete block matrices on the finite Hilbert direct sum. -/
noncomputable section
namespace SynchronousBinary.HilbertMatrix
variable {I H : Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Space (I H : Type*) := PiLp 2 (fun _ : I => H)

def coordinate (i : I) : Space I H →L[ℂ] H := PiLp.proj 2 (fun _ : I => H) i

def injection (i : I) : H →L[ℂ] Space I H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : I => H) i)

def entry (T : Space I H →L[ℂ] Space I H) (i j : I) : H →L[ℂ] H :=
  (coordinate i).comp (T.comp (injection j))

def ofMatrix (X : Matrix I I (H →L[ℂ] H)) : Space I H →L[ℂ] Space I H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => ∑ j, (X i j).comp (coordinate j)))

end SynchronousBinary.HilbertMatrix
