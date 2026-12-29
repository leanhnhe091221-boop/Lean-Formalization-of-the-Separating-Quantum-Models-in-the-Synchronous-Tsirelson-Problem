import SynchronousBinary.Tsirelson.PhysicalKernel
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Uniform amplification of physical maps. The entrywise bound below
does not depend on the auxiliary algebra or its dimension. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
namespace SynchronousBinary.Tsirelson.Physical

abbrev Big (ι A : Type*) := CStarMatrix ι ι A

variable {ι A : Type*} [CStarAlgebra A]

def tensor (X : Mat ι) (a : A) : Big ι A :=
  CStarMatrix.ofMatrix (Matrix.of fun i j => X i j • a)

@[simp] lemma tensor_apply (X : Mat ι) (a : A) (i j : ι) : tensor X a i j = X i j • a := rfl

lemma tensor_star (X : Mat ι) (a : A) : star (tensor X a) = tensor (star X) (star a) := by
  ext i j
  rw [CStarMatrix.star_apply,tensor_apply,tensor_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply,star_smul]

lemma tensor_add (X Y : Mat ι) (a : A) : tensor (X+Y) a = tensor X a + tensor Y a := by
  ext i j
  simp [add_smul]

lemma tensor_sub (X Y : Mat ι) (a : A) : tensor (X-Y) a = tensor X a - tensor Y a := by
  ext i j
  simp [sub_smul]

lemma tensor_neg (X : Mat ι) (a : A) : tensor (-X) a = -tensor X a := by
  ext i j
  simp

@[simp] lemma tensor_zero (a : A) : tensor (0 : Mat ι) a = 0 := by
  ext i j
  simp

lemma tensor_smul (z : ℝ) (X : Mat ι) (a : A) : tensor (z • X) a = z • tensor X a := by
  ext i j
  simp only [tensor_apply,Matrix.smul_apply,CStarMatrix.smul_apply]
  exact smul_assoc z (X i j) a

def tensorLeft (a : A) : Mat ι →ₗ[ℂ] Big ι A where
  toFun X := tensor X a
  map_add' X Y := tensor_add X Y a
  map_smul' z X := by
    ext i j
    simp only [tensor_apply,Matrix.smul_apply,CStarMatrix.smul_apply,RingHom.id_apply]
    exact smul_assoc z (X i j) a

lemma tensor_sum {κ : Type*} [Fintype κ] (X : κ → Mat ι) (a : A) :
    tensor (∑ k, X k) a = ∑ k, tensor (X k) a :=
  map_sum (tensorLeft a) X _

lemma tensor_mul [Fintype ι] (X Y : Mat ι) (a b : A) :
    tensor X a * tensor Y b = tensor (X*Y) (a*b) := by
  ext i j
  rw [CStarMatrix.mul_apply,tensor_apply,Matrix.mul_apply,Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ => by rw [tensor_apply,tensor_apply,smul_mul_smul_comm]

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
@[simp] lemma tensor_one : tensor (1 : Mat ι) (1 : A) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [CStarMatrix.one_apply,h]

omit [Fintype ι] in
lemma tensor_single (i j : ι) (a : A) :
    tensor (Matrix.single i j 1) a = CStarMatrix.ofMatrix (Matrix.single i j a) := by
  ext k l
  by_cases h : i = k <;> by_cases e : j = l <;>
    simp [h,e]

lemma tensor_expand (Y : Big ι A) :
    Y = ∑ i, ∑ j, tensor (Matrix.single i j 1) (Y i j) := by
  have h := congrArg (CStarMatrix.ofMatrixₗ (R := ℂ)) (Matrix.matrix_eq_sum_single (CStarMatrix.ofMatrix.symm Y))
  simp only [map_sum] at h
  simp only [tensor_single]
  exact h

lemma tensor_induction (P : Big ι A → Prop) (hz : P 0)
    (ha : ∀ X Y, P X → P Y → P (X+Y)) (hp : ∀ X a, P (tensor X a)) (Y : Big ι A) :
    P Y := by
  rw [tensor_expand Y]
  apply Finset.sum_induction _ P ha hz
  intro i _
  exact Finset.sum_induction _ P ha hz (fun j _ => hp _ _)

def amplifyₗ (F : Mat ι →ₗ[ℂ] Mat ι) : Big ι A →ₗ[ℂ] Big ι A where
  toFun Y := ∑ i, ∑ j, tensor (F (Matrix.single i j 1)) (Y i j)
  map_add' X Y := by
    have ht (Z : Mat ι) (x y : A) : tensor Z (x+y) = tensor Z x + tensor Z y := by
      ext i j; simp [smul_add]
    simp only [CStarMatrix.add_apply,ht,Finset.sum_add_distrib]
  map_smul' z X := by
    have ht (Z : Mat ι) (x : A) : tensor Z (z • x) = z • tensor Z x := by
      ext i j; simp [smul_comm z]
    simp only [CStarMatrix.smul_apply,ht,Finset.smul_sum,RingHom.id_apply]

lemma amplifyₗ_tensor (F : Mat ι →ₗ[ℂ] Mat ι) (X : Mat ι) (a : A) :
    amplifyₗ F (tensor X a) = tensor (F X) a := by
  change ∑ i, ∑ j, tensor (F (Matrix.single i j 1)) (X i j • a) = _
  conv_rhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum,tensor_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) := by
    ext k l; simp [Matrix.single_apply]
  rw [he,map_smul]
  ext k l
  rw [tensor_apply,tensor_apply,Matrix.smul_apply,smul_assoc,smul_comm]

variable [PartialOrder A] [StarOrderedRing A]

omit [DecidableEq ι] in
open CStarMatrix WithCStarModule in
lemma norm_entries (M : Big ι A) : ‖M‖ ≤ ∑ j, ∑ i, ‖M i j‖ := by
  rw [CStarMatrix.norm_def]
  refine (toCLM M).opNorm_le_bound (by positivity) fun v => ?_
  simp only [toCLM_apply_eq_sum,Finset.sum_mul]
  apply pi_norm_le_sum_norm _ |>.trans
  gcongr with i _
  change ‖∑ j, v j * M j i‖ ≤ _
  apply norm_sum_le _ _ |>.trans
  gcongr with j _
  apply norm_mul_le _ _ |>.trans
  rw [mul_comm]
  gcongr
  exact norm_apply_le_norm v j

def mass (F : Mat ι →ₗ[ℂ] Mat ι) : ℝ :=
  ∑ i, ∑ j, ∑ l, ∑ k, ‖F (Matrix.single i j 1) k l‖

theorem amplify_bound (F : Mat ι →ₗ[ℂ] Mat ι) (Y : Big ι A) :
    ‖amplifyₗ F Y‖ ≤ mass F * ‖Y‖ := by
  change ‖∑ i, ∑ j, tensor (F (Matrix.single i j 1)) (Y i j)‖ ≤ _
  simp only [mass,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  refine (norm_entries _).trans (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => ?_)
  rw [tensor_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left CStarMatrix.norm_entry_le_norm (norm_nonneg _)

def amplify (F : Mat ι →ₗ[ℂ] Mat ι) : Big ι A →L[ℝ] Big ι A :=
  ((amplifyₗ (A := A) F).restrictScalars ℝ).mkContinuous (mass F) (fun Y => amplify_bound F Y)

theorem norm_amplify (F : Mat ι →ₗ[ℂ] Mat ι) :
    ‖amplify (A := A) F‖ ≤ mass F :=
  ContinuousLinearMap.opNorm_le_bound _ (by unfold mass; positivity) (fun Y => amplify_bound F Y)

lemma amplify_tensor (F : Mat ι →ₗ[ℂ] Mat ι) (X : Mat ι) (a : A) :
    amplify F (tensor X a) = tensor (F X) a := amplifyₗ_tensor F X a

end SynchronousBinary.Tsirelson.Physical
