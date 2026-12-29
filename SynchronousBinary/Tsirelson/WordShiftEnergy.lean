import SynchronousBinary.Tsirelson.ScalarGrade
import SynchronousBinary.Tsirelson.ScalarLift

/-! The source frame has an explicit energy operator. Thus the spectral
selection rule also holds on the trial projection before transfer. This
works even when the unit of the trial algebra is a proper corner. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace.Frame
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
variable {A I : Type*} [CStarAlgebra A]
    {c : I → ℝ} {H η : ℝ} [Fintype (Lower c H)] [Fintype (TopWord c H)]
    (F : Frame c H η A)

def levelEnergy : A := H • F.p + ∑ u : Lower c H, (cost c u.val - H) •
    (F.V u.val * star (F.V u.val))

lemma levelEnergy_sa : IsSelfAdjoint F.levelEnergy := by
  simp only [IsSelfAdjoint, levelEnergy, star_add, star_sum, star_smul,
    star_trivial, star_mul, star_star, F.pp.isSelfAdjoint.star_eq]

lemma levelEnergy_p : F.levelEnergy * F.p = F.levelEnergy := by
  simp only [levelEnergy, add_mul, Finset.sum_mul, smul_mul_assoc, F.pp.isIdempotentElem.eq,
    mul_assoc, F.right_p]

lemma levelEnergy_p' : F.p * F.levelEnergy = F.levelEnergy := by
  simpa only [star_mul,F.levelEnergy_sa.star_eq,F.pp.isSelfAdjoint.star_eq] using
    congrArg star F.levelEnergy_p

lemma levelEnergy_V (w : List I) : F.levelEnergy * F.V w = cost c w • F.V w := by
  classical
  rw [levelEnergy, add_mul, smul_mul_assoc, F.left, Finset.sum_mul]
  by_cases hw : cost c w < H
  · rw [Finset.sum_eq_single (⟨w,hw⟩ : Lower c H)]
    · change H • F.V w + ((cost c w - H) • (F.V w * star (F.V w))) * F.V w = _
      rw [smul_mul_assoc,mul_assoc,F.copy _ hw,F.right, ← add_smul,add_sub_cancel]
    · intro u _ h
      rw [smul_mul_assoc,mul_assoc,F.orth _ _ u.property (fun e => h (Subtype.ext e)),
        mul_zero,smul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_zero,add_zero]
    · rcases (not_lt.mp hw).eq_or_lt with h|h
      · exact congrArg (fun t : ℝ => t • F.V w) h
      · rw [F.past _ h,smul_zero,smul_zero]
    · intro u _
      rw [smul_mul_assoc,mul_assoc,F.orth u.val w u.property (fun e => hw ((congrArg (cost c) e) ▸ u.property)),
        mul_zero,smul_zero]

lemma levelEnergy_shift (i : I) : Raises F.levelEnergy (c i) (F.shift i) := by
  apply F.ext_on_words
  · rw [mul_assoc,F.shift_p]
  · rw [add_mul,mul_assoc,F.levelEnergy_p,smul_mul_assoc,F.shift_p]
  intro w
  rw [mul_assoc,F.shift_V,F.levelEnergy_V,add_mul,mul_assoc,F.levelEnergy_V,
    mul_smul_comm,F.shift_V,smul_mul_assoc,F.shift_V,cost_cons,add_comm,add_smul]

variable [PartialOrder A] [StarOrderedRing A]

lemma levelEnergy_walk (w : List I) : Raises F.levelEnergy (cost c w) (walk F.shift F.p w) := by
  induction w with
  | nil => simp [Raises,walk,F.levelEnergy_p,F.levelEnergy_p']
  | cons i w ih =>
    rw [cost_cons,walk]
    exact (F.levelEnergy_shift i).mul ih

omit [PartialOrder A] [StarOrderedRing A] in
private lemma star_shift {z : A} {a : ℝ} (h : Raises F.levelEnergy a z) :
    (a • (1:A) + F.levelEnergy) * star z = star z * F.levelEnergy := by
  have he := congrArg star h
  simp only [star_mul,star_smul,star_trivial,star_add,F.levelEnergy_sa.star_eq] at he
  rw [add_mul,smul_mul_assoc,one_mul,add_comm]
  exact he.symm

lemma levelEnergy_gram (w : List I) : Commute F.levelEnergy (F.gram w) := by
  let z := walk F.shift F.p w
  have h := F.levelEnergy_walk w
  have h' := F.star_shift h
  rw [add_mul,smul_mul_assoc,one_mul] at h'
  change F.levelEnergy * (star z * z) = star z * z * F.levelEnergy
  have hs : F.levelEnergy * star z = star z * F.levelEnergy - cost c w • star z := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact h'
  rw [← mul_assoc,hs,sub_mul,mul_assoc,show F.levelEnergy * z =
    z * F.levelEnergy + cost c w • z from h,mul_add,mul_smul_comm,smul_mul_assoc,
    add_sub_cancel_right,mul_assoc]

lemma levelEnergy_D : Commute F.levelEnergy F.D := by
  change F.levelEnergy * F.D = F.D * F.levelEnergy
  simp only [D,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,fun w => (F.levelEnergy_gram w).eq]

lemma levelEnergy_commutes [Fintype I] [DecidableEq I] (r : ℝ) :
    Commute (Matrix.diagonal (fun i => withRoot 0 c i • (1:A) + F.levelEnergy)) (F.P r) := by
  apply commutes_blocks (F.column r) (withRoot 0 c) F.levelEnergy F.levelEnergy_sa
  rintro (_|i)
  · have hc : Commute (F.p - r • F.D) F.levelEnergy := by
      change _ * _ = _ * _
      rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,F.levelEnergy_p,F.levelEnergy_p',
        F.levelEnergy_D.eq]
    have ho : Commute (F.o r) F.levelEnergy := by
      rw [o,CFC.sqrt_eq_cfc]
      exact hc.cfc_nnreal _
    simpa only [column,withRoot,Option.elim_none,zero_smul,zero_add] using ho.symm.eq
  · have hs : Commute (CFC.sqrt F.D) F.levelEnergy := by
      rw [CFC.sqrt_eq_cfc]
      exact F.levelEnergy_D.symm.cfc_nnreal _
    change (c i • (1:A) + F.levelEnergy) * F.W r i = F.W r i * F.levelEnergy
    rw [W,mul_smul_comm,smul_mul_assoc,← mul_assoc,F.star_shift (F.levelEnergy_shift i),
      mul_assoc,mul_assoc,hs.eq]

end SynchronousBinary.Tsirelson.ScalarTrace.Frame
