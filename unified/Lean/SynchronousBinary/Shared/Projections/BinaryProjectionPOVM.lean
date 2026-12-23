import SynchronousBinary.Shared.Projections.BinaryProjectionPOVMDefinitions
import SynchronousBinary.Shared.Projections.POVMSequenceRecovery

/-! The paired POVM of a projection family satisfies exactly the recovery identities. -/
noncomputable section
namespace SynchronousBinary
open scoped ComplexOrder
variable {I A : Type*} [Fintype I] [Nonempty I]
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [Fintype I] [Nonempty I] [PartialOrder A] [StarOrderedRing A] in
lemma binaryProjectionEffects_pair (P : I → A) (c : ℝ) (i : I) :
    binaryProjectionEffects P c (i,true)+binaryProjectionEffects P c (i,false)=(c:ℂ) • 1 := by
  change (c:ℂ) • P i+(c:ℂ) • (1-P i)=(c:ℂ) • (1 : A)
  rw [← smul_add]
  congr 1
  noncomm_ring

omit [Fintype I] [Nonempty I] in
lemma binaryProjectionEffects_nonneg (P : I → A) (hP : ∀ i, IsStarProjection (P i))
    (c : ℝ) (hc : 0 ≤ c) (u : I × Bool) : 0 ≤ binaryProjectionEffects P c u := by
  dsimp [binaryProjectionEffects]
  apply smul_nonneg (Complex.nonneg_iff.mpr ⟨hc,by simp⟩)
  split_ifs
  · exact (hP u.1).nonneg
  · exact (hP u.1).one_sub.nonneg

omit [PartialOrder A] [StarOrderedRing A] in
lemma binaryProjectionEffects_sum (P : I → A) :
    (∑ u, binaryProjectionEffects P (Fintype.card I : ℝ)⁻¹ u)=1 := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : (((Fintype.card I : ℝ)⁻¹:ℝ):ℂ)*(Fintype.card I:ℂ)=1 := by
    norm_cast
    exact inv_mul_cancel₀ hcard
  have he : (∑ u : I × Bool, if u.2 then P u.1 else 1-P u.1)=
      (Fintype.card I) • (1 : A) := by
    simp [Fintype.sum_prod_type]
  simp only [binaryProjectionEffects,← Finset.smul_sum,he]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,hc,one_smul]

omit [Fintype I] [Nonempty I] [StarOrderedRing A] in
lemma binaryProjectionEffects_moment (τ : A →ₚ[ℂ] ℂ) (P : I → A) (c : ℝ) (u v : I × Bool) :
    (τ (binaryProjectionEffects P c u*binaryProjectionEffects P c v)).re =
      c^2*(τ ((if u.2 then P u.1 else 1-P u.1)*(if v.2 then P v.1 else 1-P v.1))).re := by
  simp only [binaryProjectionEffects,smul_mul_assoc,mul_smul_comm,smul_smul,map_smul,
    smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,sub_zero,add_zero]
  ring

omit [StarOrderedRing A] in
lemma tracial_effect_row_sum {J : Type*} [Fintype J] (τ : A →ₚ[ℂ] ℂ)
    (T : J → A) (hs : ∑ j, T j=1) (i : J) :
    (∑ j, (τ (T i*T j)).re)=(τ (T i)).re := by
  rw [← Complex.re_sum,← map_sum,← Finset.mul_sum,hs,mul_one]

lemma binaryProjectionEffects_recovery_identities (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1)
    (P : I → A) (hP : ∀ i, IsStarProjection (P i)) :
    let c : ℝ := (Fintype.card I : ℝ)⁻¹
    let T := binaryProjectionEffects P c
    let m : Moments (I × Bool) := fun u v => (τ (T u*T v)).re
    (∀ i, m (i,true) (i,false)=0) ∧
    (∀ i, m (i,true) (i,true)+2*m (i,true) (i,false)+m (i,false) (i,false)-
      2*c*((∑ v, m (i,true) v)+(∑ v, m (i,false) v))+c^2=0) := by
  dsimp only
  let c : ℝ := (Fintype.card I : ℝ)⁻¹
  let T := binaryProjectionEffects P c
  have hs : ∑ u, T u=1 := binaryProjectionEffects_sum P
  have horth (i : I) : (τ (T (i,true)*T (i,false))).re=0 := by
    rw [binaryProjectionEffects_moment]
    simp [(hP i).mul_one_sub_self]
  refine ⟨horth,fun i => ?_⟩
  have hrow : (∑ v, (τ (T (i,true)*T v)).re)+(∑ v, (τ (T (i,false)*T v)).re)=c := by
    rw [tracial_effect_row_sum τ T hs,tracial_effect_row_sum τ T hs,
      ← Complex.add_re,← map_add,binaryProjectionEffects_pair]
    simp [hτ]
  have hdiag : (τ (T (i,true)*T (i,true))).re+(τ (T (i,false)*T (i,false))).re=c^2 := by
    rw [binaryProjectionEffects_moment,binaryProjectionEffects_moment]
    simp only [Bool.false_eq_true,if_true,if_false,(hP i).isIdempotentElem.eq,(hP i).one_sub.isIdempotentElem.eq,
      map_sub,hτ,Complex.sub_re,Complex.one_re]
    ring
  change (τ (T (i,true)*T (i,true))).re+2*(τ (T (i,true)*T (i,false))).re+
    (τ (T (i,false)*T (i,false))).re-2*c*
      ((∑ v, (τ (T (i,true)*T v)).re)+(∑ v, (τ (T (i,false)*T v)).re))+c^2=0
  rw [horth,hrow]
  nlinarith [hdiag]

theorem binaryProjectionEffects_approximable_implies (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1)
    (P : I → A) (hP : ∀ i, IsStarProjection (P i))
    (hm : MatrixPOVMApproximable (fun u v =>
      (τ (binaryProjectionEffects P (Fintype.card I : ℝ)⁻¹ u*
        binaryProjectionEffects P (Fintype.card I : ℝ)⁻¹ v)).re)) :
    MatrixApproximable (fun i j => (τ (P i*P j)).re) := by
  let c : ℝ := (Fintype.card I : ℝ)⁻¹
  have hc : 0<c := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨ho,hv⟩ := binaryProjectionEffects_recovery_identities τ hτ P hP
  have h := paired_povm_projection_recovery _ hm c hc ho hv
  convert h using 1
  funext i j
  rw [binaryProjectionEffects_moment]
  simp only [if_true]
  change (τ (P i*P j)).re=c⁻¹^2*(c^2*(τ (P i*P j)).re)
  field_simp [hc.ne']

end SynchronousBinary
