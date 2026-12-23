import SynchronousBinary.Shared.Correlations.MaximallyEntangledTensor
import SynchronousBinary.Shared.Correlations.CommutingStrategyTable
import SynchronousBinary.Matrix.Analysis.MatrixModel

/-! Normalized matrix moments are probabilities of an explicit finite-dimensional
bipartite projection strategy, including every binary answer pair. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open GrowthAnalysis CommutingStrategy
open scoped TensorProduct
variable {ι : Type*} {d : ℕ}

lemma matrixOperator_outcome (A : Matrix (Fin d) (Fin d) ℂ) (a : Bool) :
    outcome (matrixOperator A) a=matrixOperator (outcome A a) := by
  cases a <;> simp [outcome,matrixOperator_sub,matrixOperator_one]

lemma transpose_outcome (A : Matrix (Fin d) (Fin d) ℂ) (a : Bool) :
    outcome A.transpose a=(outcome A a).transpose := by
  cases a <;> simp [outcome,Matrix.transpose_sub]

lemma maximallyEntangled_outcomes (P : ι → Matrix (Fin d) (Fin d) ℂ)
    (i j : ι) (a b : Bool) :
    inner ℂ (maximallyEntangled d) (TensorProduct.mapL
      (outcome (matrixOperator (P i)) a) (outcome (matrixOperator (P j).transpose) b)
      (maximallyEntangled d))=(outcome (P i) a*outcome (P j) b).trace/(d:ℂ) := by
  rw [matrixOperator_outcome,matrixOperator_outcome,transpose_outcome]
  exact maximallyEntangled_inner _ _

theorem exists_matrix_tensor_realization (hd : 0<d) (P : ι → Matrix (Fin d) (Fin d) ℂ)
    (hP : ∀ i, IsStarProjection (P i)) :
    ∃ (E F : ι → LocalSpace d →L[ℂ] LocalSpace d) (ψ : BipartiteSpace d d),
      (∀ i, IsStarProjection (E i)) ∧ (∀ i, IsStarProjection (F i)) ∧ ‖ψ‖=1 ∧
      ∀ i j a b, inner ℂ ψ (TensorProduct.mapL (outcome (E i) a) (outcome (F j) b) ψ)=
        (outcome (P i) a*outcome (P j) b).trace/(d:ℂ) := by
  exact ⟨(fun i => matrixOperator (P i)),(fun i => matrixOperator (P i).transpose),maximallyEntangled d,
    (fun i => matrixOperator_projection _ (hP i)),
    (fun i => matrixOperator_projection _ (transpose_projection _ (hP i))),
    maximallyEntangled_norm hd,maximallyEntangled_outcomes P⟩

lemma matrix_tensor_table (hd : 0<d) (P : ι → Matrix (Fin d) (Fin d) ℂ)
    (hP : ∀ i, IsStarProjection (P i)) :
    tensorTable (fun i => matrixOperator (P i)) (fun i => matrixOperator (P i).transpose)
      (maximallyEntangled d)=binaryTable (matrixMoments P) := by
  let τ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ := (d:ℂ)⁻¹ • Matrix.traceLinearMap (Fin d) ℂ ℂ
  have hτ (X : Matrix (Fin d) (Fin d) ℂ) : τ X=X.trace/(d:ℂ) := by
    simp [τ,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hτ1 : τ 1=1 := by
    rw [hτ]
    simp [Nat.ne_of_gt hd]
  have hm : (fun i j => (τ (P i*P j)).re)=matrixMoments P := by
    funext i j
    rw [hτ]
    simp [matrixMoments]
  funext i j a b
  have ht := projection_table_identity τ hτ1 P (fun i => (hP i).isIdempotentElem.eq) i j a b
  rw [hm] at ht
  calc
    _=((outcome (P i) a*outcome (P j) b).trace/(d:ℂ)).re :=
      congrArg Complex.re (maximallyEntangled_outcomes P i j a b)
    _=(τ (outcome (P i) a*outcome (P j) b)).re := (congrArg Complex.re (hτ _)).symm
    _=_ := ht

theorem matrixRealizable_finiteTensor (m : Moments ι) (hm : MatrixRealizable m) :
    FiniteTensorRealizable (binaryTable m) := by
  rcases hm with ⟨d,hd,P,hP,rfl⟩
  have hp (i : ι) : IsStarProjection (P i) := ⟨(hP i).1,(hP i).2⟩
  exact ⟨d,d,hd,hd,(fun i => matrixOperator (P i)),(fun i => matrixOperator (P i).transpose),
    maximallyEntangled d,(fun i => matrixOperator_projection _ (hp i)),
    (fun i => matrixOperator_projection _ (transpose_projection _ (hp i))),
    maximallyEntangled_norm hd,matrix_tensor_table hd P hp⟩

end SynchronousBinary.QuantumCorrelations
