import SynchronousBinary.Tsirelson.ResponseLiftScore
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! §12.3. The physical Hessian extended entrywise to the auxiliary
algebra. The pairing on any two physical columns is the ordinary scalar
second derivative times the trace pairing of the two coefficients. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Response.Phys
open scoped Matrix.Norms.Frobenius ComplexOrder
open Lift (Mat tensor center moment)
variable {d : ℕ} {A : Type*}

/-- Orthogonal projection to the real summation coordinates. -/
def project (d : ℕ) : Band.Mat d →ₗ[ℝ] V d where
  toFun X := ⟨(1/2 : ℝ) • (X + X.transpose) - (X.trace / d) • (1 : Band.Mat d),by
    constructor
    · rw [Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_add,
        Matrix.transpose_transpose,Matrix.transpose_smul,Matrix.transpose_one,add_comm]
    · rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_add,
        Matrix.trace_transpose,Matrix.trace_one,smul_eq_mul,smul_eq_mul]
      by_cases hd : d = 0
      · subst d
        simp [Matrix.trace]
      rw [Fintype.card_fin,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd)]
      ring⟩
  map_add' X Y := by
    apply Subtype.ext
    simp only [Matrix.transpose_add,Matrix.trace_add,add_div,Submodule.coe_add]
    module
  map_smul' z X := by
    apply Subtype.ext
    simp only [Matrix.transpose_smul,Matrix.trace_smul,Submodule.coe_smul,RingHom.id_apply,
      smul_eq_mul,mul_div_assoc]
    module

lemma project_val (X : V d) : project d X.val = X := by
  apply Subtype.ext
  change (1/2:ℝ) • (X.val + X.val.transpose) - (X.val.trace / d) • 1 = X.val
  rw [symm,traceless,zero_div,zero_smul,sub_zero]
  module

variable (H : V d →L[ℝ] V d)

section Amplification
variable [Ring A] [Algebra ℝ A]

/-- Amplification of a real physical operator on summation coordinates. -/
def ampOp : Mat A d →ₗ[ℝ] Mat A d where
  toFun X := ∑ i, ∑ j, tensor (H (project d (Matrix.single i j 1))).val (X i j)
  map_add' X Y := by
    have he (M : Band.Mat d) (a b : A) : tensor M (a+b) = tensor M a + tensor M b := by
      ext i j
      simp [smul_add]
    simp only [Matrix.add_apply,he,Finset.sum_add_distrib]
  map_smul' z X := by
    have he (M : Band.Mat d) (a : A) : tensor M (z • a) = z • tensor M a := by
      ext i j
      simp only [Lift.tensor_apply,Matrix.smul_apply,smul_comm z]
    simp only [Matrix.smul_apply,he,Finset.smul_sum,RingHom.id_apply]

private def makeTensor (a : A) : V d →ₗ[ℝ] Mat A d where
  toFun X := tensor X.val a
  map_add' X Y := by ext i j; simp [add_smul]
  map_smul' z X := by ext i j; simp [smul_smul]

lemma ampOp_tensor (X : V d) (a : A) :
    ampOp H (tensor X.val a) = tensor (H X).val a := by
  change ∑ i, ∑ j, tensor (H (project d (Matrix.single i j 1))).val (X.val i j • a) =
    makeTensor a (H X)
  have he : X = ∑ i, ∑ j, X.val i j • project d (Matrix.single i j 1) := by
    have hx : X.val = ∑ i, ∑ j, X.val i j • Matrix.single i j (1 : ℝ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single X.val]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ext k l
      simp [Matrix.single_apply]
    simpa only [map_sum,map_smul,project_val] using congrArg (project d) hx
  conv_rhs => rw [he]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change tensor _ _ = X.val i j • tensor _ a
  ext k l
  rw [Matrix.smul_apply,Lift.tensor_apply,Lift.tensor_apply,smul_comm]

lemma ampOp_amp (W : Fin d → V d) (B : Fin d → A) :
    ampOp H (amp W B) = amp (fun i => H (W i)) B := by simp only [amp,map_sum,ampOp_tensor]

lemma ampOp_riesz (hH : IsUnit H) (g : Fin d → V d) (B : Fin d → A) :
    ampOp H (amp (riesz H g) B) = amp g B := by
  simp only [ampOp_amp,riesz_apply _ _ hH]

end Amplification

private lemma dual_deriv {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (D : U ≃L[ℝ] (U →L[ℝ] ℝ)) (f : U → ℝ) (x v w : U) :
    D (fderiv ℝ (fun y => D.symm (fderiv ℝ f y)) x v) w =
      fderiv ℝ (fderiv ℝ f) x v w := by
  have h := D.symm.comp_fderiv (f := fderiv ℝ f) (x := x)
  rw [Function.comp_def] at h
  rw [h,ContinuousLinearMap.comp_apply]
  exact congrArg (fun L : U →L[ℝ] ℝ => L w) (D.apply_symm_apply _)

/-- The scalar Hessian in the coordinates of the ordinary trace. -/
lemma hess_pairing (f : V d → ℝ) (x : V d) (v w : V d) :
    ((hess f x v).val * w.val).trace = fderiv ℝ (fderiv ℝ f) x v w := by
  rw [← dual_apply]
  exact dual_deriv (dual d) f x v w

section Bilinear
variable [CStarAlgebra A] [PartialOrder A] (θ : A →ₚ[ℂ] ℂ)

def bilinearLift (X Y : Mat A d) := Lift.trace θ (ampOp H X * Y)

lemma bilinear_tensor (v w : V d) (a b : A) :
    bilinearLift H θ (tensor v.val a) (tensor w.val b) =
      dual d (H v) w * (θ (a * b)).re := by
  rw [bilinearLift,ampOp_tensor,Lift.tensor_mul,Lift.trace,Lift.tensor_trace,
    ← Complex.coe_smul,map_smul,smul_eq_mul,Complex.re_ofReal_mul,dual_apply]

lemma bilinear_hess (f : V d → ℝ) (x : V d)
    (v w : V d) (a b : A) :
    bilinearLift (hess f x) θ (tensor v.val a) (tensor w.val b) =
      fderiv ℝ (fderiv ℝ f) x v w * (θ (a * b)).re := by
  rw [bilinear_tensor,dual_apply,hess_pairing f x]

lemma bilinear_riesz (hH : IsUnit H) (g : Fin d → V d) (B : Fin d → A) (Y : Mat A d) :
    bilinearLift H θ (amp (riesz H g) B) Y =
      Lift.pair θ B (fun i => Lift.read (g i).val Y) := by
  rw [bilinearLift,ampOp_riesz H hH,amp_pair]

lemma bilinear_center (hH : IsUnit H) (g : Fin d → V d) (hg : ∑ i, g i = 0)
    (hθ : θ 1 = 1) (Q : Fin d → A) :
    bilinearLift H θ (amp (riesz H g) (center Q)) (amp (riesz H g) (center Q)) =
      quad (response H g) (moment θ Q) := by
  rw [bilinearLift,ampOp_riesz H hH,riesz_center H g θ hg hθ]

/-- Evaluation on the physical sum chart whose symmetric variables are
twice the projection variables. -/
lemma bilinear_perturbed (ε : ℝ) (f : V d → ℝ) (x : V d)
    (v w : V d) (a b : A) :
    bilinearLift (1 + ε • hess f x) θ (tensor v.val a) (tensor w.val b) =
      ((v.val * w.val).trace + ε * (fderiv ℝ (fderiv ℝ f) x v w)) * (θ (a*b)).re := by
  rw [bilinear_tensor,dual_apply,← hess_pairing f x]
  change (((v + ε • hess f x v).val * w.val).trace) * _ = _
  rw [Submodule.coe_add,Submodule.coe_smul,add_mul,smul_mul_assoc,Matrix.trace_add,
    Matrix.trace_smul,smul_eq_mul]

end Bilinear
end SynchronousBinary.Tsirelson.Response.Phys
