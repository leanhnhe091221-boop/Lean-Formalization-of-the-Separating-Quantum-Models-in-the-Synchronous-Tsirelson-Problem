import SynchronousBinary.Tsirelson.ResponseGaugeIFT
import Mathlib.Topology.Algebra.Module.Star

/-! Split the tangent complex explicitly. The section and the common
conjugations provide a continuous right inverse on the full tangent space. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Frame
open Filter Topology
set_option maxHeartbeats 900000
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
  [StarModule ℝ A] [ContinuousStar A]
variable (F : Frame A)

def herm : A →L[ℝ] A := (1/2:ℝ) •
    (ContinuousLinearMap.id ℝ A + (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap)
def tangent (i : Fin 4) : A →L[ℝ] A :=
  (1/2:ℝ) • (herm - (ContinuousLinearMap.mulLeftRight ℝ A (F.s i) (F.s i)).comp herm)
def proj (i : Fin 4) : (Fin 4 → A) →L[ℝ] A :=
  (F.tangent i).comp (ContinuousLinearMap.proj i)
def coord : (Fin 4 → A) →L[ℝ] A := ∑ i, F.w i • F.proj i
def ad (i : Fin 4) : A →L[ℝ] A :=
  (ContinuousLinearMap.mul ℝ A).flip (F.s i) - ContinuousLinearMap.mul ℝ A (F.s i)

def correction : A →L[ℝ] A :=
  (1/2:ℝ) • ∑ i, F.w i • (F.U i).comp ((F.ad i).comp (F.T i))

def right (i : Fin 4) : A →L[ℝ] A := (F.ad i).comp (F.T i + F.correction)

def discrepancy (i : Fin 4) : (Fin 4 → A) →L[ℝ] A :=
  F.proj i - (F.right i).comp F.coord

def orbit : (Fin 4 → A) →L[ℝ] A :=
  -(∑ i, F.w i • (F.U i).comp (F.discrepancy i))

theorem herm_apply (x : A) : herm x = (1/2:ℝ) • (x + star x) := rfl

theorem tangent_apply (i : Fin 4) (x : A) :
    F.tangent i x = (1/2:ℝ) • (herm x - F.s i * herm x * F.s i) := by
  simp [tangent,ContinuousLinearMap.mulLeftRight_apply,mul_assoc]

theorem proj_apply (i : Fin 4) (y : Fin 4 → A) : F.proj i y = F.tangent i (y i) := rfl

theorem coord_apply (y : Fin 4 → A) : F.coord y = ∑ i, F.w i • F.proj i y := by
  simp [coord]

omit [StarModule ℝ A] [ContinuousStar A] in
theorem ad_apply (i : Fin 4) (x : A) : F.ad i x = bracket x (F.s i) := rfl

omit [StarModule ℝ A] [ContinuousStar A] in
theorem correction_apply (x : A) : F.correction x = (1/2:ℝ) • F.C 0 x := by
  simp [correction,F.ad_apply,C_anchor]

omit [StarModule ℝ A] [ContinuousStar A] in
theorem right_apply (i : Fin 4) (x : A) :
    F.right i x = bracket (F.T i x + (1/2:ℝ) • F.C 0 x) (F.s i) := by
  change bracket (F.T i x + F.correction x) _ = _
  rw [correction_apply]

theorem discrepancy_apply (i : Fin 4) (y : Fin 4 → A) :
    F.discrepancy i y = F.proj i y - F.right i (F.coord y) := rfl

theorem orbit_apply (y : Fin 4 → A) : F.orbit y =
    -(∑ i, F.w i • F.U i (F.discrepancy i y)) := by
  simp [orbit]

theorem herm_star (x : A) : star (herm x) = herm x := by simp [herm_apply,star_smul,add_comm]

theorem proj_star (i : Fin 4) (y : Fin 4 → A) : star (F.proj i y) = F.proj i y := by
  simp [proj_apply,tangent_apply,star_smul,F.star_s,herm_star,mul_assoc]

theorem proj_ad (i : Fin 4) (y : Fin 4 → A) :
    F.proj i y = bracket ((1/2:ℝ) • (herm (y i) * F.s i)) (F.s i) := by
  rw [proj_apply,tangent_apply,bracket,smul_mul_assoc,mul_smul_comm,
    mul_assoc _ (F.s i),F.sq_s,mul_one,←mul_assoc,smul_sub]

theorem coord_star (y : Fin 4 → A) : star (F.coord y) = F.coord y := by
  simp [coord_apply,star_sum,star_smul,F.proj_star]

theorem E_coord (y : Fin 4 → A) : F.E (F.coord y) = 0 := by
  rw [coord_apply,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul,proj_ad,bracket_flip,map_neg,F.E_s,neg_zero,smul_zero]

theorem discrepancy_star (i : Fin 4) (y : Fin 4 → A) :
    star (F.discrepancy i y) = F.discrepancy i y := by
  have hs : star (F.T i (F.coord y)) = -F.T i (F.coord y) :=
    neg_eq_iff_eq_neg.mp ((F.star_T i _).symm.trans (congrArg (F.T i) (F.coord_star y)))
  rw [discrepancy_apply,right_apply,star_sub,F.proj_star]
  simp [bracket,hs,F.star_s,F.star_C,star_smul,F.coord_star,sub_eq_add_neg]
  noncomm_ring


theorem discrepancy_tangent (i : Fin 4) (y : Fin 4 → A) :
    F.s i * F.discrepancy i y + F.discrepancy i y * F.s i = 0 := by
  have h (u : A) : F.s i * bracket u (F.s i) + bracket u (F.s i) * F.s i = 0 := by
    rw [bracket,mul_sub,sub_mul,←mul_assoc _ (F.s i) u,mul_assoc u (F.s i),F.sq_s,
      one_mul,mul_one,mul_assoc]
    abel
  rw [discrepancy_apply,proj_ad,right_apply,mul_sub,sub_mul]
  rw [sub_add_sub_comm,h,h,sub_self]

theorem discrepancy_sum (y : Fin 4 → A) : ∑ i, F.w i • F.discrepancy i y = 0 := by
  let k := F.correction (F.coord y)
  have h (i : Fin 4) : F.right i (F.coord y) =
      bracket (F.T i (F.coord y)) (F.s i) + bracket k (F.s i) := by
    rw [right_apply,←correction_apply]
    unfold k bracket
    noncomm_ring
  have hb : ∑ i, F.w i • bracket k (F.s i) = 0 := by
    have he : bracket k (∑ i, F.w i • F.s i) = 0 := by
      rw [F.base,bracket,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,sub_self]
    simpa only [bracket,Finset.mul_sum,Finset.sum_mul,smul_sub,Finset.sum_sub_distrib,
      mul_smul_comm,smul_mul_assoc] using he
  simp only [discrepancy_apply,h,smul_sub,smul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    F.lift,hb,F.E_coord,sub_zero,add_zero,←F.coord_apply,sub_self]

theorem orbit_skew (y : Fin 4 → A) : star (F.orbit y) = -F.orbit y := by
  have hs (i : Fin 4) : star (F.U i (F.discrepancy i y)) = - F.U i (F.discrepancy i y) :=
    neg_eq_iff_eq_neg.mp ((F.star_U i _).symm.trans
      (congrArg (F.U i) (F.discrepancy_star i y)))
  simp [orbit_apply,star_sum,star_smul,hs,Finset.sum_neg_distrib]

theorem orbit_decomposition (ho : F.OrbitExact) (y : Fin 4 → A) (i : Fin 4) :
    bracket (F.orbit y) (F.s i) + F.right i (F.coord y) = F.proj i y := by
  obtain ⟨g,hg,he⟩ := ho (fun i => F.discrepancy i y)
    (fun j => F.discrepancy_tangent j y) (F.discrepancy_sum y)
  have h : F.orbit y = g := by
    rw [orbit_apply]
    simp_rw [←he]
    rw [F.dual,hg,zero_sub,neg_neg]
  rw [h,he,discrepancy_apply,sub_add_cancel]


theorem tangent_idem (i : Fin 4) (x : A) : F.tangent i (F.tangent i x) = F.tangent i x := by
  have hs : star (F.tangent i x) = F.tangent i x := F.proj_star i (fun _ => x)
  have eh : herm (F.tangent i x) = F.tangent i x := by rw [herm_apply,hs]; module
  have he : F.s i * F.tangent i x * F.s i = -F.tangent i x := by
    rw [tangent_apply,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,
      ←mul_assoc _ (F.s i * herm x),←mul_assoc,F.sq_s,one_mul,mul_assoc (herm x),
      F.sq_s,mul_one,←smul_neg,neg_sub]
  rw [tangent_apply,eh,he]
  module

/-- Near a fixed symmetry, its tangent projection separates symmetries. -/
theorem unique_symmetry (i : Fin 4) {y z : A} (hy : star y = y) (hz : star z = z)
    (sy : y*y = 1) (sz : z*z = 1) (dy : ‖1-F.s i*y‖ < 1) (dz : ‖1-F.s i*z‖ < 1)
    (he : F.tangent i (y-z) = 0) : y = z := by
  let d := y-z
  have h : herm (y-z) = d := by
    rw [herm_apply,star_sub,hy,hz]
    unfold d
    module
  rw [tangent_apply,h] at he
  have heq : F.s i * d * F.s i = d := (sub_eq_zero.mp
    ((smul_eq_zero.mp he).resolve_left (by norm_num))).symm
  have hc : F.s i * d = d * F.s i := by
    conv_rhs => arg 1; rw [←heq]
    rw [mul_assoc,F.sq_s,mul_one]
  have ht : (1-F.s i*y)*d + d*(1-F.s i*z) = (2:ℝ) • d := by
    have e : y*d + d*z = 0 := by
      unfold d
      rw [mul_sub,sub_mul,sy,sz]
      abel
    rw [sub_mul,one_mul,mul_sub d,mul_one,←mul_assoc d,←hc,mul_assoc (F.s i) y,mul_assoc (F.s i) d,
      sub_add_sub_comm,←mul_add,e,mul_zero,sub_zero,two_smul]
  by_contra ne
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have lt := add_lt_add
    ((norm_mul_le _ _).trans_lt (mul_lt_mul_of_pos_right dy hd))
    ((norm_mul_le _ _).trans_lt (mul_lt_mul_of_pos_left dz hd))
  have e := (norm_add_le _ _).trans_lt lt
  rw [ht,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),one_mul,mul_one,
    two_mul] at e
  exact lt_irrefl _ e

end SynchronousBinary.Tsirelson.Response.Frame
