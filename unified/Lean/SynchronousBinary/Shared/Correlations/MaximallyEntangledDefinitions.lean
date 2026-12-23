import SynchronousBinary.Shared.Correlations.FiniteTensorCoordinates
import SynchronousBinary.Definitions.FiniteTensorStrategy
import SynchronousBinary.Shared.Correlations.TensorStateMatrix

/-! Explicit local matrix operators and the diagonal maximally entangled tensor. -/
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open GrowthAnalysis
open scoped TensorProduct

def matrixOperator {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : LocalSpace d →L[ℂ] LocalSpace d :=
  ((LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin d) ℂ)).symm A).toContinuousLinearMap

def diagonalTensor (d : ℕ) : BipartiteSpace d d :=
  ∑ k : Fin d, EuclideanSpace.single k 1 ⊗ₜ[ℂ] EuclideanSpace.single k 1

def maximallyEntangled (d : ℕ) : BipartiteSpace d d :=
  (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) • diagonalTensor d

end SynchronousBinary.QuantumCorrelations
