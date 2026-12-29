import SynchronousBinary.Tsirelson.RigidAlgebraicEdges

/-! Matrix columns in the algebraic quotient. The support identities must
be retained explicitly since a zero square norm need not imply vanishing. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid.LinearRepair
variable {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A] {n : ℕ}

structure Columns (P J : Site n → A) : Prop where
  proj : ∀ i, IsStarProjection (P i)
  supp : ∀ i, J i * P 0 = J i
  ini : ∀ i, star (J i) * J i = P 0
  fin : ∀ i, J i * star (J i) = P i

namespace Columns
variable {P J : Site n → A} (c : Columns P J)
include c

lemma left (i : Site n) : P i * J i = J i := by
  rw [← c.fin,mul_assoc,c.ini,c.supp]

lemma gram {x : Site n → ℝ} {D : A} (r : Partition x D P) (i j : Site n) :
    star (J i) * J j = if i = j then P 0 else 0 := by
  by_cases he : i = j
  · rw [he,if_pos rfl,c.ini]
  rw [if_neg he,← c.left i,← c.left j,star_mul,(c.proj i).isSelfAdjoint.star_eq,
    mul_assoc,← mul_assoc (P i),r.ortho he,zero_mul,mul_zero]

end Columns

lemma path_columns (P : Site n → A) (hp : ∀ i, IsStarProjection (P i))
    (V : Fin (2*n) → A) (hi : ∀ i, star (V i) * V i = P i.castSucc)
    (hf : ∀ i, V i * star (V i) = P i.succ)
    (vs : ∀ i, V i * P i.castSucc = V i) :
    ∃ J : Site n → A, Columns P J ∧
      ∀ i, J i.succ = V i * J i.castSucc := by
  let J : Site n → A := Fin.induction (motive := fun _ => A) (P 0) fun i y => V i * y
  have hj (i : Fin (2*n)) : J i.succ = V i * J i.castSucc := Fin.induction_succ ..
  have h₀ : J 0 = P 0 := Fin.induction_zero ..
  have supp (i : Site n) : J i * P 0 = J i := by
    induction i using Fin.induction with
    | zero => rw [h₀,(hp 0).isIdempotentElem.eq]
    | succ i ih => rw [hj,mul_assoc,ih]
  have h (i : Site n) : star (J i) * J i = P 0 ∧ J i * star (J i) = P i := by
    induction i using Fin.induction with
    | zero =>
      rw [h₀,(hp 0).isSelfAdjoint.star_eq,(hp 0).isIdempotentElem.eq]
      exact ⟨rfl,rfl⟩
    | succ i ih =>
      have hv := vs i
      have hleft : P i.castSucc * J i.castSucc = J i.castSucc := by
        rw [← ih.2,mul_assoc,ih.1,supp]
      rw [hj,star_mul]
      constructor
      · rw [mul_assoc,← mul_assoc (star (V i)),hi,hleft,ih.1]
      · rw [← mul_assoc,mul_assoc (V i),ih.2,hv,hf]
  exact ⟨J,⟨hp,supp,fun i => (h i).1,fun i => (h i).2⟩,hj⟩

def Aligned (p : Pair (Site n)) (S : A) (P J : Site n → A) : Prop :=
  ∀ i, i ≠ p.endpt → J (p.flip i) = p.edgeColumn S P i * J i

lemma Realizes.reverse_step {p : Pair (Site n)} {S T : A} {P J : Site n → A}
    (r : Realizes p S T P) (c : Columns P J) {i : Site n} (hi : i ≠ p.endpt)
    (h : J (p.flip i) = p.edgeColumn S P i * J i) :
    J (p.flip (p.flip i)) = p.edgeColumn S P (p.flip i) * J (p.flip i) := by
  rw [p.inv,h,← r.adjoint hi,← mul_assoc,r.initial hi,c.left]

lemma align_from_forward {p : Pair (Site n)} {S T : A} {P J : Site n → A}
    (r : Realizes p S T P) (c : Columns P J)
    (h : ∀ i, i < p.flip i → J (p.flip i) = p.edgeColumn S P i * J i) : Aligned p S P J := by
  intro i hi
  have hne : p.flip i ≠ i := fun he => hi ((p.fixed i).mp he)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hn : p.flip i ≠ p.endpt := fun he => hi (by rw [← p.inv i,he,p.flip_endpt])
    have hs := r.reverse_step c hn (h _ (by rw [p.inv]; exact hlt))
    simp only [p.inv _] at hs
    exact hs
  · exact h i hgt

lemma align_both (p : Weights n) {S T U V : A} {P : Site n → A}
    (r : Realizes p.first S T P) (s : Realizes p.second U V P) :
    ∃ J : Site n → A, Columns P J ∧ Aligned p.first S P J ∧ Aligned p.second U P J := by
  let W (i : Fin (2*n)) := if i.val%2 = 0 then p.second.edgeColumn U P i.castSucc
    else p.first.edgeColumn S P i.castSucc
  have he (i : Fin (2*n)) : star (W i) * W i = P i.castSucc ∧ W i * star (W i) = P i.succ := by
    dsimp only [W]
    split
    · rename_i he
      have hi : i.castSucc ≠ p.second.endpt := by
        change i.castSucc ≠ Fin.last (2*n)
        simp only [ne_eq,Fin.ext_iff,Fin.val_last,Fin.val_castSucc]
        omega
      have hs : p.second.flip i.castSucc = i.succ := by
        change rightFlip _ = _
        apply Fin.ext
        simp only [rightFlip,Fin.val_castSucc,Fin.val_succ]
        split <;> omega
      exact ⟨s.initial hi,(s.final hi).trans (congrArg P hs)⟩
    · rename_i he
      have hi : i.castSucc ≠ p.first.endpt := by
        change i.castSucc ≠ 0
        simp only [ne_eq,Fin.ext_iff,Fin.val_zero,Fin.val_castSucc]
        omega
      have hs : p.first.flip i.castSucc = i.succ := by
        change leftFlip _ = _
        apply Fin.ext
        simp [leftFlip,he]
      exact ⟨r.initial hi,(r.final hi).trans (congrArg P hs)⟩
  have hw (i : Fin (2*n)) : W i * P i.castSucc = W i := by
    dsimp only [W]; split
    · exact s.right i.castSucc
    · exact r.right i.castSucc
  obtain ⟨J,c,hj⟩ := path_columns P r.spec.proj W (fun i => (he i).1) (fun i => (he i).2) hw
  refine ⟨J,c,align_from_forward r c ?_,align_from_forward s c ?_⟩
  · intro i hi
    change i < leftFlip i at hi
    have hlt : i.val < (leftFlip i).val := hi
    simp only [leftFlip] at hlt
    have ho : i.val % 2 ≠ 0 := by split at hlt <;> omega
    let j : Fin (2*n) := ⟨i.val,by omega⟩
    have hs : p.first.flip i = j.succ := by
      change leftFlip i = j.succ
      apply Fin.ext
      simp [leftFlip,ho,j]
    have hc : j.castSucc = i := Fin.ext rfl
    rw [hs,hj,hc]
    simp only [W,if_neg (show j.val%2 ≠ 0 from ho),hc]
  · intro i hi
    change i < rightFlip i at hi
    have hlt : i.val < (rightFlip i).val := hi
    simp only [rightFlip] at hlt
    have ho : i.val % 2 = 0 := by split at hlt <;> omega
    have hmax : i.val < 2*n := by split at hlt <;> omega
    let j : Fin (2*n) := ⟨i.val,hmax⟩
    have hs : p.second.flip i = j.succ := by
      change rightFlip i = j.succ
      apply Fin.ext
      simp only [rightFlip,j,Fin.val_succ]
      split <;> omega
    have hc : j.castSucc = i := Fin.ext rfl
    rw [hs,hj,hc]
    simp only [W,if_pos (show j.val%2 = 0 from ho),hc]

def Represents (J : Site n → A) (S : A) (M : Mat n) : Prop :=
  ∀ i, S * J i = ∑ j, M i j • J j

lemma represent_pair {p : Pair (Site n)} {S T : A} {P J : Site n → A}
    (r : Realizes p S T P) (c : Columns P J) (h : Aligned p S P J) :
    Represents J S p.S ∧ Represents J T p.T := by
  have hS : Represents J S p.S := by
    intro i
    have he : p.columnError S P i * J i = p.g i • J (p.flip i) := by
      by_cases e : i = p.endpt
      · rw [e,r.endpoint_zero,zero_mul,p.g_endpt,zero_smul]
      rw [h i e,← smul_mul_assoc,r.U_eq]
    rw [Pair.columnError,sub_mul,mul_assoc,c.left,smul_mul_assoc,c.left] at he
    simp only [p.S_apply,add_smul,ite_smul,zero_smul,Finset.sum_add_distrib,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [← he,add_sub_cancel]
  refine ⟨hS,?_⟩
  intro i
  have hd : (p.u • S + p.v • T) * J i = p.x i • J i := by
    rw [← c.left i,← mul_assoc,r.spec.eig,smul_mul_assoc]
  rw [add_mul,smul_mul_assoc,smul_mul_assoc,hS i] at hd
  have hsum : ∑ j, p.T i j • J j =
      p.v⁻¹ • (p.x i • J i - p.u • (∑ j, p.S i j • J j)) := by
    simp only [Pair.T,Pair.D,Matrix.smul_apply,Matrix.sub_apply,Matrix.diagonal_apply,
      smul_assoc,sub_smul,ite_smul,zero_smul,← Finset.smul_sum,Finset.sum_sub_distrib,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [hsum,← hd,add_sub_cancel_left,inv_smul_smul₀ p.hv.ne']

end SynchronousBinary.Tsirelson.Rigid.LinearRepair
