import SynchronousBinary.Shared.Projections.POVMMomentBounds
import SynchronousBinary.Matrix.Analysis.MatrixDirectSum

/-! Exact midpoint mixing of actual matrix POVMs by amplification and direct sum. -/
noncomputable section
namespace SynchronousBinary
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I]

lemma positive_block_sum {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    {A : Matrix J J ℂ} {B : Matrix K K ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ Matrix.fromBlocks A 0 0 B := by
  obtain ⟨X,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  obtain ⟨Y,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB
  have h := Matrix.posSemidef_conjTranspose_mul_self (Matrix.fromBlocks X 0 0 Y)
  simpa [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.star_eq_conjTranspose] using h.nonneg

lemma matrixPOVMRealizable_of_finite_index {J : Type*} [Fintype J] [DecidableEq J]
    (A : I → Matrix J J ℂ) (hJ : 0<Fintype.card J)
    (hA : ∀ i, 0 ≤ A i) (hs : ∑ i, A i=1) :
    MatrixPOVMRealizable (fun i j => (Matrix.trace (A i*A j)).re/Fintype.card J) := by
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J,hJ,fun i => (A i).submatrix e e,?_,?_,?_⟩
  · intro i
    exact ((hA i).posSemidef.submatrix e).nonneg
  · ext x y
    have he := congrFun (congrFun hs (e x)) (e y)
    simpa [Matrix.sum_apply,Matrix.submatrix_apply,Matrix.one_apply,e.injective.eq_iff] using he
  · funext i j
    simp only [matrixMoments,Matrix.submatrix_mul_equiv,trace_submatrix_equiv]

lemma matrixPOVMRealizable_midpoint {m n : Moments I}
    (hm : MatrixPOVMRealizable m) (hn : MatrixPOVMRealizable n) :
    MatrixPOVMRealizable (fun i j => (m i j+n i j)/2) := by
  obtain ⟨d,hd,P,hP,hPs,rfl⟩ := hm
  obtain ⟨e,he,Q,hQ,hQs,rfl⟩ := hn
  let R (i : I) := Matrix.fromBlocks
    (P i ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) 0 0
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Q i)
  have hR (i : I) : 0 ≤ R i :=
    positive_block_sum ((hP i).posSemidef.kronecker Matrix.PosSemidef.one).nonneg
      (Matrix.PosSemidef.one.kronecker (hQ i).posSemidef).nonneg
  have hRs : ∑ i, R i=1 := by
    ext x y
    rcases x with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases y with ⟨c,f⟩ | ⟨c,f⟩
    · have hp := congrFun (congrFun hPs a) c
      by_cases hac : a=c <;> by_cases hbf : b=f <;>
        simpa [R,Matrix.sum_apply,Matrix.kronecker_apply,← Finset.sum_mul,
        Matrix.one_apply,Prod.mk.injEq,ite_and,hac,hbf] using congrArg (fun z : ℂ => z*(1 : Matrix (Fin e) (Fin e) ℂ) b f) hp
    · simp [R,Matrix.sum_apply,Matrix.one_apply]
    · simp [R,Matrix.sum_apply,Matrix.one_apply]
    · have hq := congrFun (congrFun hQs b) f
      by_cases hac : a=c <;> by_cases hbf : b=f <;>
        simpa [R,Matrix.sum_apply,Matrix.kronecker_apply,← Finset.mul_sum,
        Matrix.one_apply,Prod.mk.injEq,ite_and,hac,hbf] using congrArg (fun z : ℂ => (1 : Matrix (Fin d) (Fin d) ℂ) a c*z) hq
  have hdim : 0<Fintype.card ((Fin d × Fin e) ⊕ (Fin d × Fin e)) := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    positivity
  have h := matrixPOVMRealizable_of_finite_index R hdim hR hRs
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
