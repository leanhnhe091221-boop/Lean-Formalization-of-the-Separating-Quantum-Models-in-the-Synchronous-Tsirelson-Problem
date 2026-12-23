import SynchronousBinary.Matrix.Spectral.MatrixMomentTopology
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Exact midpoint mixtures from amplified matrix projection tuples. -/
noncomputable section
namespace SynchronousBinary
open scoped Kronecker

theorem trace_submatrix_equiv {J K : Type*} [Fintype J] [Fintype K]
    (M : Matrix J J ℂ) (e : K ≃ J) : Matrix.trace (M.submatrix e e)=Matrix.trace M := by
  exact e.sum_comp (fun j => M j j)

theorem matrixRealizable_of_finite_index {ι J : Type*} [Fintype J] [DecidableEq J]
    (P : ι → Matrix J J ℂ) (hJ : 0<Fintype.card J)
    (hP : ∀ i, P i*P i=P i ∧ (P i).conjTranspose=P i) :
    MatrixRealizable (fun i j => (Matrix.trace (P i*P j)).re/Fintype.card J) := by
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J,hJ,fun i => (P i).submatrix e e,?_,?_⟩
  · intro i
    constructor
    · rw [Matrix.submatrix_mul_equiv,(hP i).1]
    · rw [Matrix.conjTranspose_submatrix,(hP i).2]
  · funext i j
    simp only [matrixMoments,Matrix.submatrix_mul_equiv,trace_submatrix_equiv]

theorem trace_block_sum {J K : Type*} [Fintype J] [Fintype K]
    (M : Matrix J J ℂ) (N : Matrix K K ℂ) :
    Matrix.trace (Matrix.fromBlocks M 0 0 N)=Matrix.trace M+Matrix.trace N := by
  simp [Matrix.trace,Matrix.diag,Fintype.sum_sum_type]

theorem matrixRealizable_midpoint {ι : Type*} {m n : Moments ι}
    (hm : MatrixRealizable m) (hn : MatrixRealizable n) :
    MatrixRealizable (fun i j => (m i j+n i j)/2) := by
  obtain ⟨d,hd,P,hP,rfl⟩ := hm
  obtain ⟨e,he,Q,hQ,rfl⟩ := hn
  let R (i : ι) := Matrix.fromBlocks
    (P i ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) 0 0
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Q i)
  have hR : ∀ i, R i*R i=R i ∧ (R i).conjTranspose=R i := by
    intro i
    constructor
    · simp [R,Matrix.fromBlocks_multiply,← Matrix.mul_kronecker_mul,(hP i).1,(hQ i).1]
    · simp [R,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_kronecker,(hP i).2,(hQ i).2]
  have hdim : 0<Fintype.card ((Fin d × Fin e) ⊕ (Fin d × Fin e)) := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    positivity
  have h := matrixRealizable_of_finite_index R hdim hR
  convert h using 1
  funext i j
  simp only [R,Matrix.fromBlocks_multiply,add_zero,zero_add,
    ← Matrix.mul_kronecker_mul,Matrix.mul_one,trace_block_sum,
    Matrix.trace_kronecker,Matrix.trace_one,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod,
    Complex.add_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,zero_mul,
    sub_zero,matrixMoments,Nat.cast_add,Nat.cast_mul]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  field_simp
  ring

end SynchronousBinary
