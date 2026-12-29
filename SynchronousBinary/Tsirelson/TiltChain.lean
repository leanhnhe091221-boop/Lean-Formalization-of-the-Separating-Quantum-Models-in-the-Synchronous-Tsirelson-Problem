import SynchronousBinary.Tsirelson.TiltTable
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The two matchings of the integer chain. The signs point away from zero.
They are opposite at every noncentral site, and both positive at the origin. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
namespace SynchronousBinary.Tsirelson.Binary
open GrowthAnalysis QuantumCorrelations CommutingStrategy
open scoped TensorProduct ComplexOrder InnerProductSpace
variable {ι : Type}
namespace Tilt.Chain
open scoped lp
abbrev V := ℓ²(ℤ,ℂ)

def jump (b : Bool) (i : ℤ) := if i % 2 = (b.toNat : ℤ) then i+1 else i-1

lemma jump_twice (b : Bool) (i : ℤ) : jump b (jump b i) = i := by
  cases b <;> simp only [jump,Bool.toNat_false,Bool.toNat_true,Int.natCast_zero,Int.natCast_one]
    <;> split_ifs <;> omega

def swap (b : Bool) : ℤ ≃ ℤ := ⟨jump b,jump b,jump_twice b,jump_twice b⟩

def spin (b : Bool) (i : ℤ) : ℝ := if i.natAbs < (jump b i).natAbs then 1 else -1

lemma spin_sq (b : Bool) (i : ℤ) : spin b i * spin b i = 1 := by
  unfold spin; split <;> norm_num

lemma abs_spin (b : Bool) (i : ℤ) : |spin b i| = 1 := by unfold spin; split <;> norm_num

lemma spin_jump (b : Bool) (i : ℤ) : spin b (jump b i) = -spin b i := by
  have h : i.natAbs ≠ (jump b i).natAbs := by unfold jump; split <;> omega
  rw [spin,jump_twice,spin]
  split_ifs <;> first | omega | norm_num

lemma other {i : ℤ} (h : i ≠ 0) (b : Bool) : spin (!b) i = -spin b i := by
  cases b <;> simp only [spin,jump,Bool.not_false,Bool.not_true,Bool.toNat_false,
    Bool.toNat_true,Int.natCast_zero,Int.natCast_one] <;> split_ifs <;> first | omega | norm_num

lemma center (b : Bool) : spin b 0 = 1 := by cases b <;> norm_num [spin,jump]

def weight (i : ℤ) : ℝ := (1/2)^i.natAbs

lemma weight_rec (b : Bool) (i : ℤ) :
    5 * weight i - 3 * (spin b i * weight i) - 4 * weight (jump b i) = 0 := by
  unfold spin weight
  split
  · have he : (jump b i).natAbs = i.natAbs+1 := by unfold jump at *; split_ifs at * <;> omega
    rw [he,pow_succ]
    ring
  · have he : i.natAbs = (jump b i).natAbs+1 := by unfold jump at *; split_ifs at * <;> omega
    rw [he,pow_succ]
    ring

def ket (i : ℤ) : V := lp.single 2 i 1
lemma ket_norm (i : ℤ) : ‖ket i‖ = 1 := by
  rw [ket,lp.norm_single (by norm_num),norm_one]

lemma ket_eval (i j : ℤ) : ket i j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst j; rw [ket,lp.single_apply_self,if_pos rfl]
  rw [ket,lp.single_apply_ne _ _ _ h,if_neg h]

lemma ket_inner (i j : ℤ) : inner ℂ (ket i) (ket j) = if i = j then 1 else 0 := by
  change inner ℂ (lp.single 2 i (1:ℂ)) (ket j) = _
  rw [lp.inner_single_left,ket_eval]
  simp

def signed (e : ℤ ≃ ℤ) (s : ℤ → ℝ) (hs : ∀ i, |s i| = 1) : V →ₗᵢ[ℂ] V where
  toFun x := ⟨fun i => s i • x (e i),
    (memℓp_gen_iff (by norm_num : 0 < (2:ENNReal).toReal)).mpr (by
      simp only [norm_smul,Real.norm_eq_abs,hs,one_mul]
      exact e.summable_iff.mpr ((memℓp_gen_iff (by norm_num : 0 < (2:ENNReal).toReal)).mp
        (lp.memℓp x)))⟩
  map_add' x y := by apply lp.ext; funext i; exact smul_add _ _ _
  map_smul' z x := by
    apply lp.ext; funext i
    exact smul_comm (s i) z (x (e i))
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2:ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (2:ENNReal).toReal) x]
    apply congrArg (fun t : ℝ => t ^ (1/(2:ENNReal).toReal))
    change (∑' i, ‖s i • x (e i)‖ ^ (2:ENNReal).toReal) = _
    simp only [norm_smul,Real.norm_eq_abs,hs,one_mul]
    exact e.tsum_eq (fun i => ‖x i‖ ^ (2:ENNReal).toReal)

lemma sign_of_involution (T : V →ₗᵢ[ℂ] V) (ht : ∀ x, T (T x) = x) :
    Sign T.toContinuousLinearMap := by
  constructor
  · rw [IsSelfAdjoint,ContinuousLinearMap.star_eq_adjoint,eq_comm,
      ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    change inner ℂ (T x) y = inner ℂ x (T y)
    exact (congrArg (inner ℂ (T x)) (ht y).symm).trans (T.inner_map_map x (T y))
  · exact ContinuousLinearMap.ext ht

def Z (b : Bool) : Op V :=
  (signed (Equiv.refl _) (spin b) (abs_spin b)).toContinuousLinearMap
def X (b : Bool) : Op V :=
  (signed (swap b) (fun _ => 1) (fun _ => abs_one)).toContinuousLinearMap

lemma Z_eval (b : Bool) (x : V) (i : ℤ) : Z b x i = spin b i • x i := rfl
lemma X_eval (b : Bool) (x : V) (i : ℤ) : X b x i = x (jump b i) := one_smul ℝ _

lemma Z_sign (b : Bool) : Sign (Z b) := by
  apply sign_of_involution
  intro x; apply lp.ext; funext i
  change Z b (Z b x) i = _
  rw [Z_eval,Z_eval,smul_smul,spin_sq,one_smul]

lemma X_sign (b : Bool) : Sign (X b) := by
  apply sign_of_involution
  intro x; apply lp.ext; funext i
  change X b (X b x) i = _
  rw [X_eval,X_eval,jump_twice]

lemma anti (b : Bool) : Z b * X b + X b * Z b = 0 := by
  apply ContinuousLinearMap.ext
  intro x; apply lp.ext; funext i
  change Z b (X b x) i + X b (Z b x) i = 0
  rw [Z_eval,X_eval,X_eval,Z_eval,spin_jump,neg_smul,add_neg_cancel]

lemma Z_ket (b : Bool) (i : ℤ) : Z b (ket i) = (spin b i : ℂ) • ket i := by
  apply lp.ext; funext j
  change Z b (ket i) j = (spin b i : ℂ) • ket i j
  rw [Z_eval,ket_eval,Complex.coe_smul]
  split
  · subst j; rfl
  simp

lemma X_ket (b : Bool) (i : ℤ) : X b (ket i) = ket (jump b i) := by
  apply lp.ext; funext j
  rw [X_eval,ket_eval,ket_eval]
  have he : jump b j = i ↔ j = jump b i := by
    constructor <;> intro h
    · rw [← h,jump_twice]
    · rw [h,jump_twice]
  simp only [he]

end Tilt.Chain
end SynchronousBinary.Tsirelson.Binary
