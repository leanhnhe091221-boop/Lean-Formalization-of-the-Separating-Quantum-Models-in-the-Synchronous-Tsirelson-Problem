import SynchronousBinary.Tsirelson.ScalarGrade

/-! ## Normalizing the positive-cost entries of a minimizing column -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {c : I → ℝ} {H η r : ℝ} [Fintype (Lower c H)] [Fintype (TopWord c H)]

variable [Fintype I]

lemma normalize (W : I → A) (E L : A) (e : IsStarProjection E) (hL : IsSelfAdjoint L)
    (hr : 0 < r) (hf : (∑ i, (X W i - Y W i)) = E - r • (1 : A))
    (he : ∀ i, W i * E = 0)
    (lift : ∀ i, (c i • (1 : A) + L) * W i = W i * L) :
    ∃ (S : I → A) (D : A), D = 1 + ∑ i, star (S i) * D * S i ∧
      r • (D * E) = E ∧ (∑ i, S i * star (S i)) = 1-E ∧
      (∀ i, Raises L (c i) (S i)) ∧ (∀ i, W i = Real.sqrt r • (star (S i)*CFC.sqrt D)) ∧
      r • D = r • (1 : A) + ∑ i, X W i := by
  have hX : (∑ i, X W i) * L = L * (∑ i, X W i) := by
    rw [Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrArg star (lift i)
    simp only [star_mul,star_add,star_smul,star_one,star_trivial,hL.star_eq] at h
    have h' : (c i • (1 : A) + L) * X W i = X W i * (c i • (1 : A) + L) := by
      rw [X,← mul_assoc,lift,mul_assoc,← h,mul_assoc]
    rw [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one] at h'
    exact (add_left_cancel h').symm
  let D := 1 + r⁻¹ • ∑ i, X W i
  have hx : r • D = r • (1 : A) + ∑ i, X W i := by
    dsimp only [D]
    rw [smul_add,smul_inv_smul₀ hr.ne']
  have hy : r • D = E + ∑ i, Y W i := by
    rw [Finset.sum_sub_distrib] at hf
    rw [hx,sub_eq_iff_eq_add.mp hf]; abel
  have de : r • (D * E) = E := by
    rw [← smul_mul_assoc,hy,add_mul,e.isIdempotentElem.eq,Finset.sum_mul]
    simp only [Y,mul_assoc,he,mul_zero,Finset.sum_const_zero,add_zero]
  have le : 1 ≤ D := le_add_of_nonneg_right (smul_nonneg (inv_nonneg.mpr hr.le)
    (Finset.sum_nonneg fun _ _ => mul_star_self_nonneg _))
  have pos := zero_le_one.trans le
  let B := CFC.sqrt D
  have sb : IsSelfAdjoint B := (CFC.sqrt_nonneg D).isSelfAdjoint
  have bb : B*B=D := CFC.sqrt_mul_sqrt_self _ pos
  have unit : IsUnit B := (CFC.isUnit_sqrt_iff _ pos).mpr
    (CStarAlgebra.isUnit_of_le (1 : A) le isStrictlyPositive_one)
  have bl : B * L = L * B := by
    have h : Commute D L := by
      change (1 + r⁻¹ • ∑ i, X W i) * L = L * (1 + r⁻¹ • ∑ i, X W i)
      rw [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,hX]
    dsimp only [B]
    rw [CFC.sqrt_eq_cfc]
    exact h.cfc_nnreal _
  have be : B * E = E * B := by
    have h : Commute D E := by
      apply (smul_right_injective _ hr.ne') <;> dsimp only
      rw [de]
      simpa only [star_smul,star_trivial,star_mul,pos.isSelfAdjoint.star_eq,
        e.isSelfAdjoint.star_eq] using congrArg star de.symm
    dsimp only [B]
    rw [CFC.sqrt_eq_cfc]
    exact h.cfc_nnreal _
  let S := fun i => Ring.inverse B * ((Real.sqrt r)⁻¹ • star (W i))
  have bs (i : I) : B*S i=(Real.sqrt r)⁻¹ • star (W i) := by
    dsimp only [S]
    rw [← mul_assoc,Ring.mul_inverse_cancel _ unit,one_mul]
  have sw (i : I) : star (W i) = Real.sqrt r • (B*S i) := by
    rw [bs,smul_inv_smul₀ (Real.sqrt_pos.mpr hr).ne']
  have w (i : I) : W i = Real.sqrt r • (star (S i)*B) := by
    simpa only [star_star,star_smul,star_trivial,star_mul,sb.star_eq] using congrArg star (sw i)
  refine ⟨S,D,?_,de,?_,?_,w,hx⟩
  · apply (smul_right_injective _ hr.ne') <;> dsimp only
    rw [hx,smul_add,Finset.smul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [X,sw,w,smul_mul_assoc,mul_smul_comm,smul_smul,Real.mul_self_sqrt hr.le,
      mul_assoc,← mul_assoc B,bb,mul_assoc]
  · have ys : r • (B * (∑ i, S i * star (S i)) * B) = ∑ i, Y W i := by
      rw [Finset.mul_sum,Finset.sum_mul,Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Y,sw,w,smul_mul_assoc,mul_smul_comm,smul_smul,Real.mul_self_sqrt hr.le]
      simp only [mul_assoc]
    apply unit.mul_left_cancel
    apply unit.mul_right_cancel
    apply (smul_right_injective _ hr.ne') <;> dsimp only
    rw [ys,mul_sub,mul_one,sub_mul,bb,mul_assoc B E,← be,← mul_assoc,bb,smul_sub,de,hy]
    abel
  · intro i
    have h := congrArg star (lift i)
    simp only [star_mul,star_add,star_smul,star_one,star_trivial,hL.star_eq,mul_add,
      mul_smul_comm,mul_one] at h
    unfold Raises
    apply unit.mul_left_cancel
    rw [← mul_assoc,bl,mul_assoc,bs,mul_add,← mul_assoc,bs,mul_smul_comm,mul_smul_comm,bs,
      smul_mul_assoc,← h,smul_add,smul_comm (Real.sqrt r)⁻¹,add_comm]

end SynchronousBinary.Tsirelson.ScalarTrace
