import SynchronousBinary.Shared.Projections.DiagonalSpectralDefinitions
import SynchronousBinary.Eight.Clocks.ClockScalarDefinitions

/-! The scalar clock Hamiltonian and its positive-coordinate projection. -/
noncomputable section
namespace SynchronousBinary.ClockTrace
variable {I : Type*} [Fintype I] [DecidableEq I]

def levels (γ : ℝ) (x : I → ℝ) : I ⊕ I → ℝ :=
  Sum.elim (fun i => γ*x i) (fun i => -x i)

def hamiltonian (γ : ℝ) (x : I → ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  MatrixSpectral.scalarDiagonal (levels γ x)

def horizontal : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.diagonal (Sum.elim (fun _ : I => 1) (fun _ : I => 0))

end SynchronousBinary.ClockTrace
