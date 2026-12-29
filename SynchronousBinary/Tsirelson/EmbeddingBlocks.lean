import SynchronousBinary.Tsirelson.EmbeddingSelection
import SynchronousBinary.MatrixAmplification
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi

/-! §12.2. The separated-block commutator.
The skew-adjoint solution has a size-independent normalized Hilbert–Schmidt
bound. Conjugation to first order then leaves exactly the diagonal blocks. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson.Response.Blocks
open MatrixAnalysis Rigid.LinearRepair
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
variable {d k : ℕ}

def label (j : Fin (d*k)) : Fin d := (finProdFinEquiv.symm j).1

def anchor (k : ℕ) (μ : Fin d → ℝ) : CMatrix (d*k) :=
  Matrix.diagonal fun j => (μ (label j) : ℂ)

/-- This is zero within each diagonal block by the convention 0⁻¹ = 0. -/
def skew (μ : Fin d → ℝ) (Z : CMatrix (d*k)) : CMatrix (d*k) :=
  Matrix.of fun i j => ((μ (label i) - μ (label j))⁻¹ : ℝ) • Z i j

def block (Z : CMatrix (d*k)) (j : Fin d) : CMatrix k :=
  Z.submatrix (fun a => finProdFinEquiv (j,a)) (fun a => finProdFinEquiv (j,a))

def join (d k : ℕ) : (Fin d → CMatrix k) →⋆ₐ[ℂ] CMatrix (d*k) :=
  let diag : (Fin d → CMatrix k) →⋆ₐ[ℂ] Matrix (Fin d) (Fin d) (CMatrix k) :=
    { Matrix.diagonalAlgHom ℂ with
      map_star' := fun X => (Matrix.diagonal_conjTranspose X).symm }
  (matrixBlockFlatten d k).toStarAlgHom.comp (CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom.comp diag)

theorem join_apply (X : Fin d → CMatrix k) (i j : Fin d) (a b : Fin k) :
    join d k X (finProdFinEquiv (i,a)) (finProdFinEquiv (j,b)) =
      (if i = j then X i else 0) a b := by
  change matrixBlockFlatten d k (CStarMatrix.ofMatrixStarAlgEquiv (Matrix.diagonal X))
    (finProdFinEquiv (i,a)) (finProdFinEquiv (j,b)) = _
  rw [matrixBlockFlatten_apply]
  exact congrArg (fun M : CMatrix k => M a b) (Matrix.diagonal_apply X i j)

theorem anchor_sa (k : ℕ) (μ : Fin d → ℝ) : IsSelfAdjoint (anchor k μ) := by
  unfold IsSelfAdjoint anchor
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1
  funext j
  simp

theorem block_sa (Z : CMatrix (d*k)) (hZ : IsSelfAdjoint Z) (j : Fin d) :
    IsSelfAdjoint (block Z j) := by
  unfold IsSelfAdjoint block
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, ← Matrix.star_eq_conjTranspose,
    hZ.star_eq]

theorem skew_star (μ : Fin d → ℝ) (Z : CMatrix (d*k)) (hZ : IsSelfAdjoint Z) :
    star (skew μ Z) = -skew μ Z := by
  ext i j
  rw [Matrix.star_apply,skew,Matrix.of_apply,star_smul,star_trivial,
    ← Matrix.star_apply Z,hZ.star_eq,Matrix.neg_apply,Matrix.of_apply]
  rw [← neg_sub (μ (label i)), inv_neg, neg_smul]

theorem skew_bound (μ : Fin d → ℝ) (Z : CMatrix (d*k)) {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ i j, i ≠ j → |(μ i - μ j)⁻¹| ≤ L) :
    ‖(matrixTrace (d*k)).toPreGNS (skew μ Z)‖ ≤ L * ‖(matrixTrace (d*k)).toPreGNS Z‖ := by
  rw [matrixTrace_norm,matrixTrace_norm]
  apply (sq_le_sq₀ (hsNorm_nonneg _) (mul_nonneg hL (hsNorm_nonneg _))).mp
  rw [mul_pow,hsNorm_sq,hsNorm_sq,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [Finset.mul_sum,skew,Matrix.of_apply,norm_smul,Real.norm_eq_abs,mul_pow]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (abs_nonneg _)
  by_cases h : label i = label j
  · simpa [h] using hL
  · exact hg _ _ h

theorem anchor_eq (k : ℕ) (μ : Fin d → ℝ) :
    anchor k μ = join d k (fun i => μ i • (1 : CMatrix k)) := by
  ext x y
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective y
  rw [join_apply,anchor,Matrix.diagonal_apply]
  by_cases h : i=j
  · subst j
    simp [label,Matrix.smul_apply,Matrix.one_apply,Complex.real_smul]
  · simp [h]

theorem cancel (μ : Fin d → ℝ) (hi : Function.Injective μ) (Z : CMatrix (d*k)) :
    Z + (skew μ Z * anchor k μ - anchor k μ * skew μ Z) = join d k (block Z) := by
  ext x y
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective y
  rw [join_apply,Matrix.add_apply,Matrix.sub_apply,anchor,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [skew,Matrix.of_apply,label,Equiv.symm_apply_apply]
  by_cases h : i=j
  · subst j
    simp [block]
  · have hn : (μ i : ℂ) - μ j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi.ne h)
    simp only [if_neg h,Matrix.zero_apply,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_sub]
    field_simp
    ring

theorem join_trace (X : Fin d → CMatrix k) :
    normalizedTrace (join d k X) = (∑ i, normalizedTrace (X i)) / d := by
  change normalizedTrace (matrixBlockFlatten d k (CStarMatrix.ofMatrixStarAlgEquiv (Matrix.diagonal X))) = _
  rw [matrixBlockFlatten_normalizedTrace]
  change (∑ i, normalizedTrace (Matrix.diagonal X i i)) / d = _
  simp

theorem join_cfc (X : Fin d → CMatrix k) (hx : ∀ i, IsSelfAdjoint (X i))
    (f : ℝ → ℝ) (hf : Continuous f) :
    normalizedTrace (cfc f (join d k X)) = (∑ i, normalizedTrace (cfc f (X i))) / d := by
  have h : IsSelfAdjoint X := funext fun i => (hx i).star_eq
  rw [← (join d k).map_cfc f X hf.continuousOn (map_continuous _) h (h.map _),
    cfc_map_pi (S := ℂ) f X hf.continuousOn h hx,join_trace]

end SynchronousBinary.Tsirelson.Response.Blocks
