import SynchronousBinary.Tsirelson.ScalarTelescope

/-! ## Saturation of all copies below the threshold -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {c : I → ℝ} {H η r : ℝ} [Fintype (Lower c H)] [Fintype (TopWord c H)]


lemma row_contraction [Fintype I] (S : I → A) {E : A} (e : IsStarProjection E)
    (h : (∑ i, S i * star (S i)) = 1-E) (w : List I) :
    star (walk S 1 w * E) * (walk S 1 w * E) ≤ E := by
  have le (i) : star (S i) * S i ≤ 1 := by
    apply contraction_flip
    have b := Finset.single_le_sum (f:=fun j => S j * star (S j))
      (fun j _ => mul_star_self_nonneg _) (Finset.mem_univ i)
    rw [h] at b
    exact b.trans (sub_le_self _ e.nonneg)
  induction w with
  | nil => simp only [walk,one_mul,e.isSelfAdjoint.star_eq,e.isIdempotentElem.eq,le_refl]
  | cons i l ih =>
    have h := star_left_conjugate_le_conjugate (le i) (walk S 1 l * E)
    rw [mul_one] at h
    apply le_trans _ ih
    simpa only [walk,star_mul,mul_assoc] using h

lemma full_copy {K : Type*} [Fintype K] (τ : A →ₗ[ℝ] ℝ)
    (cyc : ∀ a b, τ (a*b) = τ (b*a)) (pos : ∀ x, 0 ≤ τ (star x * x))
    (faith : ∀ x, τ (star x * x) = 0 → x = 0)
    (V : K → A) (E : A) (le : ∀ u, star (V u) * V u ≤ E)
    (sum : τ (∑ u, V u * star (V u)) = ∑ _ : K, τ E) (u : K) :
    star (V u) * V u = E := by
  let D := fun v => E - star (V v) * V v
  have eq (v) : star (CFC.sqrt (D v)) * CFC.sqrt (D v) = D v := by
    rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,
      CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr (le v))]
  have h : (∑ v, τ (star (CFC.sqrt (D v)) * CFC.sqrt (D v))) = 0 := by
    simp only [eq,D,map_sub,Finset.sum_sub_distrib,← sum,map_sum,
      fun v => cyc (star (V v)) (V v),sub_self]
  have z := faith _ ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => pos _)).mp h u
    (Finset.mem_univ _))
  have d : D u = 0 := by rw [← eq,z,mul_zero]
  exact (sub_eq_zero.mp d).symm

abbrev grade (c : I → ℝ) (H : ℝ) :=
  levels (fun u : Lower c H => cost c u.val) H

lemma saturated_level (P : Option (Lower c H) → A) (hp : ∀ u, IsStarProjection (P u))
    (hs : (∑ u, P u) = 1)
    (W : List I → A) (E : A) (hE : ∀ u, grade c H u = 0 ∨ P u * E = 0)
    (raise : ∀ u, Raises (energy P (grade c H)) (cost c u) (W u))
    (total : (∑ u : Lower c H, (W u.val * E)*star (W u.val * E)) +
      (∑ t : TopWord c H, (W t.val * E)*star (W t.val * E)) = 1) :
    (∑ u : Lower c H, (W u.val * E)*star (W u.val * E)) = ∑ u, P (some u) := by
  let d := grade c H
  let L := energy P d
  let V := fun u => W u * E
  have le : L * E = 0 := by
    unfold L energy
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun u _ => ?_
    rcases hE u with h|h
    · rw [show d u = 0 from h,zero_smul,zero_mul]
    · rw [smul_mul_assoc,h,smul_zero]
  have ev (w) : L * V w = cost c w • V w := by
    dsimp only [V]
    rw [← mul_assoc,(show L * W w = W w * L + cost c w • W w from raise w),
      add_mul,mul_assoc,le,mul_zero,zero_add,smul_mul_assoc]
  have z (u w) (ne : d u ≠ cost c w) : P u * V w = 0 := by
    have h : (d u - cost c w) • (P u * V w) = 0 := by
      rw [sub_smul,← smul_mul_assoc,← mul_smul_comm,← energy_left P d hp hs,
        mul_assoc,← ev]
      exact sub_self _
    exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne)
  have lo (u : Lower c H) : P none * V u.val = 0 := z _ _ u.property.ne'
  have hi (t : TopWord c H) : P none * V t.val = V t.val := by
    have h := congrArg (fun x => x * V t.val) hs
    have h' (u : Lower c H) : P (some u) * V t.val = 0 :=
      z _ _ (u.property.ne ∘ fun eq => eq.trans t.property)
    simpa only [Fintype.sum_option,add_mul,Finset.sum_mul,h',Finset.sum_const_zero,
      add_zero,one_mul] using h
  have h : (∑ t : TopWord c H, V t.val * star (V t.val)) = P none := by
    have h : (∑ u : Lower c H, V u.val*star (V u.val)) +
      (∑ t : TopWord c H, V t.val*star (V t.val)) = 1 := total
    simpa only [mul_add,Finset.mul_sum,← mul_assoc,lo,hi,zero_mul,Finset.sum_const_zero,
      zero_add,mul_one] using congrArg (fun x => P none * x) h
  rw [Fintype.sum_option, add_comm] at hs
  apply add_right_cancel (b:=P none)
  exact (by rw [← h]; exact total : (∑ u : Lower c H, (W u.val * E)*star (W u.val * E)) +
    P none = 1).trans hs.symm

end SynchronousBinary.Tsirelson.ScalarTrace
