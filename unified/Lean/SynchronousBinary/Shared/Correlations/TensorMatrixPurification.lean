import SynchronousBinary.Shared.Correlations.MaximallyEntangledTensor
import SynchronousBinary.Shared.Correlations.DensityMoments
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Vectorization of a matrix and purification of an arbitrary normalized positive density. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open GrowthAnalysis QuantumMatrices MatrixAnalysis
open scoped TensorProduct MatrixOrder ComplexOrder Matrix.Norms.L2Operator

def matrixTensor {d e : ℕ} (X : Matrix (Fin e) (Fin d) ℂ) : BipartiteSpace d e :=
  ((EuclideanSpace.basisFun (Fin d) ℂ).tensorProduct
    (EuclideanSpace.basisFun (Fin e) ℂ)).repr.symm (WithLp.toLp 2 (fun ij => X ij.2 ij.1))

lemma tensorStateMatrix_matrixTensor {d e : ℕ} (X : Matrix (Fin e) (Fin d) ℂ) :
    tensorStateMatrix d e (matrixTensor X)=X := by
  ext j i
  simp [tensorStateMatrix,matrixTensor]

lemma matrixTensor_norm {d e : ℕ} (X : Matrix (Fin e) (Fin d) ℂ) :
    ‖matrixTensor X‖=rectHSNorm 1 X := by
  rw [←tensorStateMatrix_norm,tensorStateMatrix_matrixTensor]

lemma tensor_inner_trace {d e : ℕ} (ξ ζ : BipartiteSpace d e) :
    inner ℂ ξ ζ=(tensorStateMatrix d e ζ*(tensorStateMatrix d e ξ).conjTranspose).trace := by
  rw [tensorStateMatrix_inner]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply]

lemma tensorStateMatrix_mapL {d e : ℕ}
    (A : LocalSpace d →L[ℂ] LocalSpace d) (B : LocalSpace e →L[ℂ] LocalSpace e)
    (ψ : BipartiteSpace d e) :
    tensorStateMatrix d e (TensorProduct.mapL A B ψ)=
      localMatrix B*tensorStateMatrix d e ψ*(localMatrix A).transpose := by
  have h : TensorProduct.mapL A B=TensorProduct.mapL (1 : LocalSpace d →L[ℂ] LocalSpace d) B*
      TensorProduct.mapL A (1 : LocalSpace e →L[ℂ] LocalSpace e) := by
    rw [←TensorProduct.mapL_mul,one_mul,mul_one]
  rw [h]
  have hb := tensorStateMatrix_bob B (A.rTensor (LocalSpace e) ψ)
  rw [tensorStateMatrix_alice] at hb
  simpa only [ContinuousLinearMap.lTensor_eq_mapL,ContinuousLinearMap.rTensor_eq_mapL,
    mul_apply_eq_comp,Matrix.mul_assoc,ContinuousLinearMap.one_def] using hb

lemma matrixTensor_expectation {d : ℕ} (X A B : Matrix (Fin d) (Fin d) ℂ) :
    inner ℂ (matrixTensor X)
      (TensorProduct.mapL (matrixOperator A.transpose) (matrixOperator B) (matrixTensor X))=
      (B*X*A*X.conjTranspose).trace := by
  rw [tensor_inner_trace,tensorStateMatrix_mapL,tensorStateMatrix_matrixTensor,
    localMatrix_matrixOperator,localMatrix_matrixOperator,Matrix.transpose_transpose]

def densityTensor {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : BipartiteSpace d d :=
  matrixTensor (CFC.sqrt ρ)

lemma densityTensor_norm {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : 0≤ρ) (htr : ρ.trace=1) : ‖densityTensor ρ‖=1 := by
  rw [densityTensor,matrixTensor_norm,rectHSNorm_eq_sqrt_gram]
  rw [(CFC.sqrt_nonneg ρ).isSelfAdjoint.isHermitian.eq,CFC.sqrt_mul_sqrt_self ρ hρ,htr]
  norm_num

lemma densityTensor_expectation {d : ℕ} (ρ A B : Matrix (Fin d) (Fin d) ℂ)
    (hρ : 0≤ρ) (hA : Commute A ρ) (hB : Commute B ρ) :
    inner ℂ (densityTensor ρ)
      (TensorProduct.mapL (matrixOperator A.transpose) (matrixOperator B) (densityTensor ρ))=
      (A*B*ρ).trace := by
  have hc : Commute (CFC.sqrt ρ) A := hA.symm.cfcₙ_nnreal NNReal.sqrt
  rw [densityTensor,matrixTensor_expectation,(CFC.sqrt_nonneg ρ).isSelfAdjoint.isHermitian.eq]
  calc
    _=(B*A*(CFC.sqrt ρ*CFC.sqrt ρ)).trace := by rw [Matrix.mul_assoc B,hc.eq]; simp only [Matrix.mul_assoc]
    _=(B*A*ρ).trace := by rw [CFC.sqrt_mul_sqrt_self ρ hρ]
    _=(A*B*ρ).trace := by
      rw [Matrix.mul_assoc,Matrix.trace_mul_comm B,Matrix.mul_assoc,←hB.eq,←Matrix.mul_assoc]

end SynchronousBinary.QuantumCorrelations
