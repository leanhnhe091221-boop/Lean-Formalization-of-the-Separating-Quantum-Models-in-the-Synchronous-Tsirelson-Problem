import SynchronousBinary.Tsirelson.PhysicalAmplify
import SynchronousBinary.Tsirelson.ResponseGauge

/-! Physical maps in the gauge equations of §7.1, amplified to arbitrary
auxiliary C*-algebras. In particular no auxiliary trace is needed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
namespace SynchronousBinary.Tsirelson.Physical
open Response

variable {ι A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [Fintype ι] [DecidableEq ι]

def slice (φ : A →ₗ[ℂ] ℂ) : Big ι A →ₗ[ℂ] Mat ι :=
  φ.mapMatrix.comp CStarMatrix.ofMatrixₗ.symm.toLinearMap

omit [PartialOrder A] [StarOrderedRing A] [Fintype ι] [DecidableEq ι] in
lemma slice_tensor (φ : A →ₗ[ℂ] ℂ) (X : Mat ι) (a : A) :
    slice φ (tensor X a) = φ a • X := by
  ext i j
  change φ (X i j • a) = _
  rw [map_smul,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

omit [PartialOrder A] [StarOrderedRing A] [Fintype ι] [DecidableEq ι] in
lemma slice_ext {X Y : Big ι A} (h : ∀ φ : A →ₗ[ℂ] ℂ, slice φ X = slice φ Y) : X = Y := by
  ext i j
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  rw [map_sub,sub_eq_zero]
  exact congrFun (congrFun (h φ) i) j

lemma slice_amplify (φ : A →ₗ[ℂ] ℂ) (F : Mat ι →ₗ[ℂ] Mat ι) (X : Big ι A) :
    slice φ (amplify F X) = F (slice φ X) := by
  induction X using tensor_induction with
  | hz => simp
  | ha X Y hx hy => rw [map_add,map_add,map_add (slice φ),map_add,hx,hy]
  | hp X a => rw [amplify_tensor,slice_tensor,slice_tensor,map_smul]

omit [PartialOrder A] [StarOrderedRing A] in
lemma slice_left (φ : A →ₗ[ℂ] ℂ) (s : Mat ι) (X : Big ι A) :
    slice φ (tensor s 1 * X) = s * slice φ X := by
  induction X using tensor_induction with
  | hz => simp
  | ha X Y hx hy => rw [mul_add,map_add,map_add,mul_add,hx,hy]
  | hp X a => rw [tensor_mul,one_mul,slice_tensor,slice_tensor,mul_smul_comm]

omit [PartialOrder A] [StarOrderedRing A] in
lemma slice_right (φ : A →ₗ[ℂ] ℂ) (s : Mat ι) (X : Big ι A) :
    slice φ (X * tensor s 1) = slice φ X * s := by
  induction X using tensor_induction with
  | hz => simp
  | ha X Y hx hy => rw [add_mul,map_add,map_add,add_mul,hx,hy]
  | hp X a => rw [tensor_mul,mul_one,slice_tensor,slice_tensor,smul_mul_assoc]

omit [PartialOrder A] [StarOrderedRing A] in
lemma slice_D (φ : A →ₗ[ℂ] ℂ) (s : Mat ι) (X : Big ι A) :
    slice φ (bracket X (tensor s 1)) = D s (slice φ X) := by
  rw [bracket,map_sub,slice_left,slice_right,D_apply]

lemma amplify_star (F : Mat ι →ₗ[ℂ] Mat ι)
    (h : ∀ X, F (star X) = -star (F X)) (X : Big ι A) :
    amplify F (star X) = -star (amplify F X) := by
  induction X using tensor_induction with
  | hz => simp
  | ha X Y hx hy => rw [star_add,map_add,map_add (amplify F) X Y,star_add,hx,hy,neg_add]
  | hp X a => rw [tensor_star,amplify_tensor,amplify_tensor,tensor_star,h,tensor_neg]

lemma amplify_adj (F G : Mat ι →ₗ[ℂ] Mat ι)
    (h : ∀ X Y, (F X * Y).trace = (X * G Y).trace) (X Y : Big ι A) :
    amplify E (amplify F X * Y) = amplify E (X * amplify G Y) := by
  induction X using tensor_induction with
  | hz => simp
  | ha X Z hx hz => rw [map_add,add_mul,add_mul,map_add,map_add (amplify E) (_ * _),hx,hz]
  | hp X a =>
    induction Y using tensor_induction with
    | hz => simp
    | ha Y Z hy hz => rw [map_add,mul_add,mul_add,map_add,map_add (amplify E) (_ * _),hy,hz]
    | hp Y b =>
      rw [amplify_tensor,amplify_tensor,tensor_mul,tensor_mul,amplify_tensor,amplify_tensor,
        E_apply,E_apply,h]

lemma amplify_adj_bracket (F G : Mat ι →ₗ[ℂ] Mat ι)
    (h : ∀ X Y, (F X * Y).trace = (X * G Y).trace) (X Y : Big ι A) :
    amplify E (bracket (amplify F X) Y) = amplify E (bracket X (amplify G Y)) := by
  have hh (Z W : Mat ι) : (G Z * W).trace = (Z * F W).trace := by
    rw [Matrix.trace_mul_comm,← h,Matrix.trace_mul_comm]
  rw [bracket,bracket,map_sub,map_sub,amplify_adj F G h,amplify_adj G F hh]

lemma E_multiply (X Y : Mat ι) : E (E X * Y) = E X * E Y := by
  rw [E_apply X,smul_mul_assoc,smul_mul_assoc,one_mul,one_mul,map_smul]

lemma E_multiply' (X Y : Mat ι) : E (X * E Y) = E X * E Y := by
  rw [E_apply Y,mul_smul_comm,mul_smul_comm,mul_one,mul_one,map_smul]

lemma amplify_E_bracket (X Y : Big ι A) :
    amplify E (bracket (amplify E X) Y) = bracket (amplify E X) (amplify E Y) := by
  have ha (Z W V : Big ι A) : bracket (Z+W) V = bracket Z V + bracket W V := by
    rw [bracket,bracket,bracket,mul_add,add_mul,add_sub_add_comm]
  have hb (Z W V : Big ι A) : bracket Z (W+V) = bracket Z W + bracket Z V := by
    rw [bracket,bracket,bracket,mul_add,add_mul,add_sub_add_comm]
  induction X using tensor_induction with
  | hz => simp [bracket]
  | ha X Z hx hz => rw [map_add,ha,map_add,ha,hx,hz]
  | hp X a =>
    induction Y using tensor_induction with
    | hz => simp [bracket]
    | ha Y Z hy hz => rw [hb,map_add,map_add (amplify E) Y Z,hb,hy,hz]
    | hp Y b =>
      simp only [bracket,amplify_tensor,tensor_mul,map_sub,E_multiply,E_multiply']

variable [Nonempty ι]
namespace Block
variable (p : Block ι)

/-- The gauge data of Lemma 7.2 for a block over any auxiliary algebra. -/
def frame (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Frame (Big ι A) where
  w := p.w
  b := p.b
  s i := tensor (p.s i) 1
  E := amplify E
  T i := amplify (p.T i)
  U i := amplify (p.U i)
  star_s i := by rw [tensor_star,(p.self i).star_eq,star_one]
  sq_s i := by rw [tensor_mul,p.sq,one_mul,tensor_one]
  base := by simp_rw [← tensor_smul,← tensor_sum,p.balance,tensor_smul,tensor_one]
  idem X := by
    apply slice_ext
    intro φ
    simp only [slice_amplify,E_E]
  star_E X := by
    induction X using tensor_induction with
    | hz => simp
    | ha X Y hx hy => rw [star_add,map_add,map_add (amplify E) X Y,star_add,hx,hy]
    | hp X a => rw [tensor_star,amplify_tensor,amplify_tensor,tensor_star,E_star]
  E_s i X := by
    apply slice_ext
    intro φ
    rw [slice_amplify,bracket,map_sub,slice_left,slice_right,map_zero,E_apply,Matrix.trace_sub,
      Matrix.trace_mul_comm,sub_self,zero_div,zero_smul]
  E_br := amplify_E_bracket
  adj i := amplify_adj_bracket _ _ (p.adj i)
  E_U i X := by
    apply slice_ext
    intro φ
    rw [slice_amplify,slice_amplify,p.E_U,map_zero]
  star_T i := amplify_star _ (p.star_T i)
  star_U i := amplify_star _ (p.star_U i)
  lift X := by
    apply slice_ext
    intro φ
    simp only [map_sum,LinearMap.map_smul_of_tower,slice_D,slice_amplify,map_sub,p.lift]
  dual X := by
    apply slice_ext
    intro φ
    simp only [map_sum,LinearMap.map_smul_of_tower,slice_amplify,slice_D,map_sub,p.dual]

theorem orbit_exact (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    (p.frame A).OrbitExact := by
  intro V ht hw
  let G := -∑ i, p.w i • amplify (p.U i) (V i)
  have hG (φ : A →ₗ[ℂ] ℂ) : slice φ G = p.K (fun i => slice φ (V i)) := by
    simp only [G,map_neg,map_sum,LinearMap.map_smul_of_tower,slice_amplify,K_apply]
  refine ⟨G,?_,?_⟩
  · change amplify E G = 0
    apply slice_ext
    intro φ
    rw [slice_amplify,hG,E_K,map_zero]
  · intro i
    change bracket G (tensor (p.s i) 1) = V i
    apply slice_ext
    intro φ
    rw [slice_D,hG]
    apply p.orbit
    · intro j
      have h : tensor (p.s j) 1 * V j + V j * tensor (p.s j) 1 = 0 := ht j
      simpa only [map_add,slice_left,slice_right,map_zero] using congrArg (slice φ) h
    · change ∑ i, p.w i • V i = 0 at hw
      simpa only [map_sum,LinearMap.map_smul_of_tower,map_zero] using congrArg (slice φ) hw

end Block
end SynchronousBinary.Tsirelson.Physical
