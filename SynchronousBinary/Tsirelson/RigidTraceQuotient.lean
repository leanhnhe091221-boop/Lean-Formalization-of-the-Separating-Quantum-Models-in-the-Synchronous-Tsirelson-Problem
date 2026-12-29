import SynchronousBinary.Tsirelson.RigidAlgebraicUnits
import SynchronousBinary.TracialSequenceTrace

/-! Bounded sections modulo errors bounded by a fixed multiple of η in the
normalized trace 2-norm. This is a purely algebraic quotient. In particular,
neither norm closedness of the ideal nor positivity of its quotient is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid.LinearRepair
open scoped ComplexOrder
open Reduction
universe u

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

structure Repairable (τ : B →ₚ[ℂ] ℂ) : Prop where
  cyclic : ∀ a b, τ (a*b) = τ (b*a)
  round : ∀ X : B, 0 ≤ X → ∃ P : B, IsStarProjection P ∧
    ‖τ.toPreGNS (X-P)‖ ≤ 2*‖τ.toPreGNS (X*X-X)‖
  polar : ∀ X : B, ∃ u : B, star u*u=1 ∧ u*star u=1 ∧
    ‖τ.toPreGNS (X-u)‖ ≤ ‖τ.toPreGNS (star X*X-1)‖
  compare : ∀ P Q : B, IsStarProjection P → IsStarProjection Q →
    ∃ u : B, star u*u=1 ∧ u*star u=1 ∧
      ‖τ.toPreGNS (P-u*Q*star u)‖^2 ≤ |(τ P).re - (τ Q).re|

structure Trial where
  A : Type u
  [algebra : CStarAlgebra A]
  [nonzero : Nontrivial A]
  [ord : PartialOrder A]
  [ordered : StarOrderedRing A]
  τ : A →ₚ[ℂ] ℂ
  good : Repairable τ
  η : ℝ
  pos : 0 ≤ η

attribute [scoped instance] Trial.algebra Trial.nonzero Trial.ord Trial.ordered

namespace Trial
variable (c : ℕ → Trial.{u})
abbrev Sections := ProdAlg (fun k => (c k).A)

def errors : Ideal (Sections c) where
  carrier a := ∃ K : ℝ, 0 ≤ K ∧ ∀ i, ‖(c i).τ.toPreGNS (a i)‖ ≤ K * (c i).η
  zero_mem' := by
    refine ⟨0,le_rfl,fun i => ?_⟩
    change ‖(c i).τ.toPreGNS 0‖ ≤ _
    simp
  add_mem' := by
    rintro a b ⟨K,hK,ha⟩ ⟨L,hL,hb⟩
    refine ⟨K+L,add_nonneg hK hL,fun i => ?_⟩
    change ‖(c i).τ.toPreGNS (a i+b i)‖ ≤ _
    rw [map_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ha i) (hb i))
  smul_mem' := by
    rintro b a ⟨K,hK,ha⟩
    refine ⟨‖b‖*K,mul_nonneg (norm_nonneg _) hK,fun i => ?_⟩
    rw [mul_assoc]
    exact (TracialUltrapower.traceTwoNorm_mul_left (c i).τ (b i) (a i)).trans
      (mul_le_mul (bound _ b i) (ha i) (norm_nonneg _) (norm_nonneg _))

instance twoSided : (errors c).IsTwoSided where
  mul_mem_of_left b h := by
    rename_i a
    obtain ⟨K,hK,ha⟩ := h
    refine ⟨‖b‖*K,mul_nonneg (norm_nonneg _) hK,fun i => ?_⟩
    rw [mul_assoc]
    exact (TracialGNS.preGNS_norm_mul_right (c i).τ (c i).good.cyclic (b i) (a i)).trans
      (mul_le_mul (bound _ b i) (ha i) (norm_nonneg _) (norm_nonneg _))

lemma errors_star (a : Sections c) (h : a ∈ errors c) : star a ∈ errors c := by
  obtain ⟨K,hK,ha⟩ := h
  refine ⟨K,hK,fun i => ?_⟩
  change ‖(c i).τ.toPreGNS (star (a i))‖ ≤ _
  rw [TracialGNS.preGNS_norm_star _ (c i).good.cyclic]
  exact ha i

abbrev Target := Sections c ⧸ errors c

def send : Sections c →+* Target c := Ideal.Quotient.mk _

lemma surj : Function.Surjective (send c) := Ideal.Quotient.mk_surjective

instance starTarget : Star (Target c) where
  star := Quotient.lift (fun a => send c (star a)) (by
    intro a b h
    apply Ideal.Quotient.eq.mpr
    rw [← star_sub a b]
    exact errors_star c (a-b) ((Submodule.quotientRel_def _).mp h))

lemma send_star (a : Sections c) : star (send c a) = send c (star a) := rfl

instance starRingTarget : StarRing (Target c) where
  star_involutive x := by obtain ⟨a,rfl⟩ := surj c x; simp only [send_star,star_star]
  star_mul x y := by
    obtain ⟨a,rfl⟩ := surj c x
    obtain ⟨b,rfl⟩ := surj c y
    rw [← map_mul,send_star,star_mul,map_mul,send_star,send_star]
  star_add x y := by
    obtain ⟨a,rfl⟩ := surj c x
    obtain ⟨b,rfl⟩ := surj c y
    rw [← map_add,send_star,star_add,map_add,send_star,send_star]

instance starModuleTarget : StarModule ℝ (Target c) where
  star_smul z x := by
    obtain ⟨a,rfl⟩ := surj c x
    change send c (star (z • a)) = send c (star z • star a)
    rw [star_smul]

def q : Sections c →⋆ₐ[ℝ] Target c where
  __ := send c
  commutes' _ := rfl
  map_star' _ := rfl

lemma q_surj : Function.Surjective (q c) := surj c

lemma q_zero (a : Sections c) : q c a = 0 ↔
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i, ‖(c i).τ.toPreGNS (a i)‖ ≤ K * (c i).η :=
  Ideal.Quotient.eq_zero_iff_mem

lemma q_eq (a b : Sections c) : q c a = q c b ↔
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i, ‖(c i).τ.toPreGNS (a i-b i)‖ ≤ K * (c i).η :=
  Ideal.Quotient.eq

lemma drift_estimate (τ : B →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b) = τ (b*a))
    {D W : B} (hD : ‖D‖ ≤ 2) (t : ℝ) (ht : 4 < t) :
    (t-4)*‖τ.toPreGNS W‖ ≤ ‖τ.toPreGNS (D*W-W*shift D t)‖ := by
  have hl := (TracialUltrapower.traceTwoNorm_mul_left τ D W).trans
    (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  have hr := (TracialGNS.preGNS_norm_mul_right τ htr D W).trans
    (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  have he : τ.toPreGNS (t • W) = τ.toPreGNS (D*W-W*D) - τ.toPreGNS (D*W-W*shift D t) := by
    rw [← map_sub,shift,mul_add,mul_smul_comm,mul_one]
    congr 1
    abel
  have hn : ‖τ.toPreGNS (t • W)‖ = t * ‖τ.toPreGNS W‖ := by
    rw [show t • W = (t:ℂ) • W by rw [Complex.coe_smul],map_smul,norm_smul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  have h₁ := norm_sub_le (τ.toPreGNS (D*W-W*D)) (τ.toPreGNS (D*W-W*shift D t))
  rw [← he,hn] at h₁
  have h₂ : ‖τ.toPreGNS (D*W-W*D)‖ ≤ ‖τ.toPreGNS (D*W)‖ + ‖τ.toPreGNS (W*D)‖ := by
    rw [map_sub]; exact norm_sub_le _ _
  linarith

lemma drifts (D : Sections c) (hD : ‖D‖ ≤ 2) : Drifts (q c D) := by
  intro t ht V hv
  obtain ⟨W,rfl⟩ := q_surj c V
  have hz : q c (D*W-W*shift D t) = 0 := by
    simp only [shift,map_sub,map_mul,map_add,map_smul,map_one]
    exact sub_eq_zero.mpr hv
  obtain ⟨K,hK,h⟩ := (q_zero c _).mp hz
  apply (q_zero c W).mpr
  have hp : 0 < t-4 := by linarith
  refine ⟨K/(t-4),div_nonneg hK hp.le,fun i => ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
  exact (drift_estimate (c i).τ (c i).good.cyclic (D := D i) (W := W i)
    ((bound _ D i).trans hD) t ht).trans (h i)

lemma lower_bound (G : Sections c) (hG : ‖G‖ ≤ 2) (b : ℝ) (hb : 0 < b) :
    LowerBound (b • (1 : Target c) - q c G) := by
  intro t ht
  have hp : 0 < t+b := by linarith
  have hn : ‖(t+b)⁻¹ • G‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_lt_iff₀ hp]
    linarith
  have hi := isUnit_one_sub_of_norm_lt_one hn
  have hu : IsUnit ((t+b) • (1 - (t+b)⁻¹ • G)) := by
    rw [Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr hp.ne').map (algebraMap ℝ (Sections c))).mul hi
  have he := hu.map (q c)
  rw [map_smul,map_sub,map_smul,map_one,smul_sub,smul_smul,mul_inv_cancel₀ hp.ne',one_smul] at he
  rw [show shift (b • (1:Target c)-q c G) t = (t+b) • (1:Target c) - q c G by
    unfold shift; module]
  exact he

end Trial
end SynchronousBinary.Tsirelson.Rigid.LinearRepair
