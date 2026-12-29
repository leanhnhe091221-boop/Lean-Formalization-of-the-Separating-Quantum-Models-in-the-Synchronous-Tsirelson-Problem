import SynchronousBinary.Tsirelson.ScalarGram
import SynchronousBinary.Tsirelson.ScalarTraceBound
import SynchronousBinary.ProjectionPairCompletion
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! ## Reconstructing the minimizing projection from a frame -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {c : I → ℝ} {H η r : ℝ} [Fintype (Lower c H)] [Fintype (TopWord c H)]

lemma contraction_flip (x : A) (h : x * star x ≤ 1) : star x * x ≤ 1 := by
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _),
    CStarRing.norm_star_mul_self, ← CStarRing.norm_self_mul_star]
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (mul_star_self_nonneg x)).mpr h

lemma supported_sqrt {x p : A} (h : x * p = x) : CFC.sqrt x * p = CFC.sqrt x := by
  have z := ProjectionDifference.sqrt_mul_zero x (1-p) (by rw [mul_sub,mul_one,h,sub_self])
  rw [mul_sub,mul_one,sub_eq_zero] at z
  exact z.symm

namespace Frame
variable (F : Frame c H η A)

lemma D_pos : 0 ≤ F.D := add_nonneg
  (Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _)
  (Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _)

lemma sqrt_p : CFC.sqrt F.D * F.p = CFC.sqrt F.D := supported_sqrt F.D_p

lemma p_sqrt : F.p * CFC.sqrt F.D = CFC.sqrt F.D := by
  simpa only [star_mul,F.pp.isSelfAdjoint.star_eq,
    (CFC.sqrt_nonneg F.D).isSelfAdjoint.star_eq] using congrArg star F.sqrt_p

lemma e_le : F.e ≤ F.p := (F.ep.le_iff_mul_eq_left F.pp).mpr F.root_right

def W (r : ℝ) (i : I) := Real.sqrt r • (star (F.shift i) * CFC.sqrt F.D)
def o (r : ℝ) := CFC.sqrt (F.p - r • F.D)
def column (r : ℝ) := withRoot (F.o r) (F.W r)
def P (r : ℝ) := blocks (F.column r)

lemma W_star (r : ℝ) (i : I) : star (F.W r i) =
    Real.sqrt r • (CFC.sqrt F.D * F.shift i) := by
  simp only [W,star_smul,star_mul,star_star,star_trivial,
    (CFC.sqrt_nonneg F.D).isSelfAdjoint.star_eq]

lemma W_block (hr : 0 < r) (i j : I) : blocks (F.W r) i j =
    r • (star (F.shift i) * F.D * F.shift j) := by
  rw [blocks,F.W_star,W,smul_mul_assoc,mul_smul_comm,smul_smul,Real.mul_self_sqrt hr.le,
    mul_assoc,← mul_assoc (CFC.sqrt F.D), CFC.sqrt_mul_sqrt_self _ F.D_pos, mul_assoc]

lemma W_Y (hr : 0 < r) (i : I) : Y (F.W r) i =
    r • (CFC.sqrt F.D * (F.shift i * star (F.shift i)) * CFC.sqrt F.D) := by
  rw [Y,F.W_star,W,smul_mul_assoc,mul_smul_comm,smul_smul,Real.mul_self_sqrt hr.le]
  simp only [mul_assoc]

variable [Fintype I]

lemma shift_contraction (i : I) : star (F.shift i) * F.shift i ≤ 1 := by
  apply contraction_flip
  have le := Finset.single_le_sum
    (f:=fun j => F.shift j * star (F.shift j)) (fun _ _ => mul_star_self_nonneg _)
    (Finset.mem_univ i)
  rw [F.shift_row] at le
  exact le.trans ((sub_le_self _ F.ep.nonneg).trans F.pp.le_one)

lemma gram_le (w : List I) : F.gram w ≤ F.p := by
  induction w with
  | nil => exact F.gram_nil.le
  | cons i u ih =>
    have h := star_left_conjugate_le_conjugate (F.shift_contraction i) (walk F.shift F.p u)
    rw [mul_one] at h
    apply le_trans _ ih
    simpa only [gram,walk,star_mul,mul_assoc] using h

lemma D_le (hr : 0 < r) (hs : r * (Fintype.card (Lower c H) + η) = 1) :
    r • F.D ≤ F.p := by
  have h : F.D ≤ (Fintype.card (Lower c H) + η) • F.p := by
    rw [F.D_eq, add_smul, Nat.cast_smul_eq_nsmul]
    refine add_le_add ?_ (smul_le_smul_of_nonneg_left F.e_le F.hη.le)
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun (u : Lower c H) _ => F.gram_le u.val)
  simpa only [smul_smul,hs,one_smul] using smul_le_smul_of_nonneg_left h hr.le

lemma W_sum_X (hr : 0 < r) : (∑ i, X (F.W r) i) = r • (F.D - F.p) := by
  have hrec := F.D_rec
  have eq : F.D - F.p = ∑ i, star (F.shift i) * F.D * F.shift i := by
    conv_lhs => rw [hrec]
    abel
  rw [eq,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ => F.W_block hr i i)

omit [Fintype I] [PartialOrder A] [StarOrderedRing A] in
lemma scaled_root (hs : r * (Fintype.card (Lower c H) + η) = 1) : r • (F.D * F.e) = F.e := by
  rw [F.D_e,smul_smul,hs,one_smul]

omit [Fintype I] in
lemma sqrt_commutes : Commute (CFC.sqrt F.D) F.e := by
  have h : Commute F.D F.e := by
    have h := congrArg star F.D_e
    simp only [star_mul, F.ep.isSelfAdjoint.star_eq, F.D_pos.isSelfAdjoint.star_eq,
      star_smul, star_trivial] at h
    exact F.D_e.trans h.symm
  rw [CFC.sqrt_eq_cfc]
  exact h.cfc_nnreal _

lemma W_sum_Y (hr : 0 < r) (hs : r * (Fintype.card (Lower c H) + η) = 1) :
    (∑ i, Y (F.W r) i) = r • F.D - F.e := by
  simp_rw [F.W_Y hr]
  rw [← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, F.shift_row,
    mul_sub, sub_mul, F.sqrt_p, CFC.sqrt_mul_sqrt_self _ F.D_pos,
    mul_assoc, ← F.sqrt_commutes.eq, ← mul_assoc, CFC.sqrt_mul_sqrt_self _ F.D_pos,
    smul_sub,F.scaled_root hs]

lemma o_square (hr : 0 < r) (hs : r * (Fintype.card (Lower c H) + η) = 1) :
    F.o r * F.o r = F.p - r • F.D :=
  CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr (F.D_le hr hs))

omit [Fintype I] in
lemma o_star (r : ℝ) : star (F.o r) = F.o r := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq

lemma column_sums (hr : 0 < r) (hs : r * (Fintype.card (Lower c H) + η) = 1) :
    (∑ i, X (F.column r) i) = (1-r) • F.p ∧
    (∑ i, Y (F.column r) i) = F.p - F.e := by
  constructor
  · rw [Fintype.sum_option]
    change F.o r * star (F.o r) + (∑ i, X (F.W r) i) = _
    rw [F.o_star, F.o_square hr hs,F.W_sum_X hr,sub_smul,one_smul,smul_sub]
    abel
  · rw [Fintype.sum_option]
    change star (F.o r) * F.o r + (∑ i, Y (F.W r) i) = _
    rw [F.o_star,F.o_square hr hs,F.W_sum_Y hr hs]
    abel


omit [Fintype I] in
theorem column_support {J : Type*} [Fintype J] (W : J → A)
    (B : A) (p : IsStarProjection B) (eq : (∑ i, Y W i) = B) (i : J) :
    W i * B = W i := by
  have le : star (W i) * W i ≤ B := by
    rw [← eq]
    exact Finset.single_le_sum (f:=Y W) (fun j _ => star_mul_self_nonneg _) (Finset.mem_univ i)
  have z : W i * (1-B) = 0 := by
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    apply le_antisymm _ (star_mul_self_nonneg _)
    have h := star_left_conjugate_le_conjugate le (1-B)
    rw [mul_assoc _ B, p.mul_one_sub_self, mul_zero] at h
    simpa only [star_mul,mul_assoc] using h
  rw [mul_sub,mul_one,sub_eq_zero] at z
  exact z.symm

omit [Fintype I] [PartialOrder A] [StarOrderedRing A] in
lemma column_initial : IsStarProjection (F.p - F.e) := F.ep.sub_of_mul_eq_left F.pp F.root_right

theorem lift (hr : 0 < r) (hs : r * (Fintype.card (Lower c H) + η) = 1) :
    IsStarProjection (F.P r) ∧ (∑ i, F.P r i i) = (1-r) • F.p := by
  obtain ⟨sx,sy⟩ := F.column_sums hr hs
  exact projection_of_column (F.column r) _ _ _ (column_support _ _ F.column_initial sy) sx sy

end Frame
end SynchronousBinary.Tsirelson.ScalarTrace
