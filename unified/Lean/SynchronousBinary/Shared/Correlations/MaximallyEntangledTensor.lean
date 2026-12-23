import SynchronousBinary.Shared.Correlations.MaximallyEntangledDefinitions

/-! The exact complex trace formula for the explicit maximally entangled state. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open GrowthAnalysis QuantumMatrices
open scoped TensorProduct

lemma localMatrix_matrixOperator {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    localMatrix (matrixOperator A)=A := by
  exact (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin d) ℂ)).apply_symm_apply A

lemma matrixOperator_single {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    matrixOperator A (EuclideanSpace.single j 1) i=A i j := by
  rw [← localMatrix_apply,localMatrix_matrixOperator]

lemma matrixOperator_one (d : ℕ) : matrixOperator (1 : Matrix (Fin d) (Fin d) ℂ)=1 := by
  unfold matrixOperator
  rw [map_one]
  rfl

lemma matrixOperator_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    matrixOperator (A-B)=matrixOperator A-matrixOperator B := by
  simp only [matrixOperator,map_sub]

lemma matrixOperator_projection {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : IsStarProjection A) :
    IsStarProjection (matrixOperator A) := by
  apply LinearMap.isStarProjection_toContinuousLinearMap_iff.mpr
  exact hA.map (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin d) ℂ)).symm

lemma transpose_projection {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : IsStarProjection A) :
    IsStarProjection A.transpose := by
  constructor
  · change A.transpose*A.transpose=A.transpose
    rw [← Matrix.transpose_mul,hA.isIdempotentElem.eq]
  · exact hA.isSelfAdjoint.isHermitian.transpose

lemma diagonalTensor_inner (d : ℕ) : inner ℂ (diagonalTensor d) (diagonalTensor d)=(d:ℂ) := by
  classical
  simp [diagonalTensor,inner_sum,sum_inner,TensorProduct.inner_tmul,EuclideanSpace.inner_single_left]

lemma diagonalTensor_trace {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    inner ℂ (diagonalTensor d)
      (TensorProduct.mapL (matrixOperator A) (matrixOperator B.transpose) (diagonalTensor d))=
        (A*B).trace := by
  classical
  simp only [diagonalTensor,map_sum,inner_sum,sum_inner,TensorProduct.mapL_tmul,
    TensorProduct.inner_tmul,EuclideanSpace.inner_single_left,map_one,one_mul,
    matrixOperator_single,Matrix.transpose_apply,Matrix.trace,Matrix.diag,Matrix.mul_apply]
  rw [Finset.sum_comm]

lemma maximallyEntangled_inner {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    inner ℂ (maximallyEntangled d)
      (TensorProduct.mapL (matrixOperator A) (matrixOperator B.transpose) (maximallyEntangled d))=
        (A*B).trace/(d:ℂ) := by
  have hd : (Real.sqrt (d:ℝ))^2=(d:ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  have hc : ((Real.sqrt (d:ℝ):ℝ):ℂ)^2=(d:ℂ) := by exact_mod_cast hd
  let c : ℂ := (((Real.sqrt (d:ℝ))⁻¹:ℝ):ℂ)
  let T := TensorProduct.mapL (matrixOperator A) (matrixOperator B.transpose)
  have hm : T (maximallyEntangled d)=c • T (diagonalTensor d) := map_smul T c _
  have hstar : star c=c := by
    dsimp [c]
    simp
  have hcoef : star c*c=(d:ℂ)⁻¹ := by
    rw [hstar]
    dsimp [c]
    rw [Complex.ofReal_inv]
    calc
      _=(((Real.sqrt (d:ℝ):ℝ):ℂ)^2)⁻¹ := by ring
      _=_ := by rw [hc]
  calc
    _=inner ℂ (c • diagonalTensor d) (c • T (diagonalTensor d)) :=
      congrArg (fun y => inner ℂ (maximallyEntangled d) y) hm
    _=star c*inner ℂ (diagonalTensor d) (c • T (diagonalTensor d)) :=
      inner_smul_left (𝕜 := ℂ) (diagonalTensor d) (c • T (diagonalTensor d)) c
    _=star c*(c*inner ℂ (diagonalTensor d) (T (diagonalTensor d))) :=
      congrArg (fun z => star c*z)
        (inner_smul_right (𝕜 := ℂ) (diagonalTensor d) (T (diagonalTensor d)) c)
    _=star c*(c*(A*B).trace) :=
      congrArg (fun z => star c*(c*z)) (diagonalTensor_trace A B)
    _=(star c*c)*(A*B).trace := by ring
    _=_ := by rw [hcoef,inv_mul_eq_div]

lemma maximallyEntangled_norm {d : ℕ} (hd : 0<d) : ‖maximallyEntangled d‖=1 := by
  have h := maximallyEntangled_inner (1 : Matrix (Fin d) (Fin d) ℂ) 1
  simp only [matrixOperator_one,Matrix.transpose_one,mul_one,Matrix.trace_one,Fintype.card_fin] at h
  change inner ℂ (maximallyEntangled d)
    (TensorProduct.mapL (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) (maximallyEntangled d))=(d:ℂ)/(d:ℂ) at h
  rw [TensorProduct.mapL_id_id] at h
  change inner ℂ (maximallyEntangled d) (maximallyEntangled d)=(d:ℂ)/(d:ℂ) at h
  rw [div_self (by exact_mod_cast (Nat.ne_of_gt hd))] at h
  have hn := norm_sq_eq_re_inner (𝕜 := ℂ) (maximallyEntangled d)
  rw [h] at hn
  change ‖maximallyEntangled d‖^2=1 at hn
  nlinarith [norm_nonneg (maximallyEntangled d)]

end SynchronousBinary.QuantumCorrelations
