import SynchronousBinary.Tsirelson.PermuteReflection
import SynchronousBinary.Tsirelson.AppendixAPhysical

/-! In the rescaled path basis, the diagonal entries and products
of opposite entries on the same edge are unchanged. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix Permute
set_option maxHeartbeats 850000

variable {n : ℕ}

abbrev Edge (p : Rigid.Pair (Rigid.Site n)) := {i : Rigid.Site n // i < p.flip i}
def src (p : Rigid.Pair (Rigid.Site n)) (i : Edge p) := i.val
def tgt (p : Rigid.Pair (Rigid.Site n)) (i : Edge p) := p.flip i.val

theorem edges_cover (q : Rigid.Weights n) (k : Fin (2*n)) :
    (∃ j, src q.first j = k.castSucc ∧ tgt q.first j = k.succ) ∨
    (∃ j, src q.second j = k.castSucc ∧ tgt q.second j = k.succ) := by
  have h : k.castSucc < k.succ := by simp [Fin.lt_def]
  have he (p : Rigid.Pair (Rigid.Site n)) (hf : p.flip k.castSucc = k.succ) :
      ∃ j, src p j = k.castSucc ∧ tgt p j = k.succ :=
    ⟨⟨k.castSucc,by rwa [hf]⟩,rfl,hf⟩
  by_cases hk : k.val % 2 = 0
  · exact .inr (he _ ((second_matching q _ _ h.ne).mpr (.inl ⟨hk,rfl⟩)))
  exact .inl (he _ ((first_matching q _ _ h.ne).mpr (.inl ⟨by
      change k.val % 2 = 1
      omega,rfl⟩)))

def matched_reflection (q : Rigid.Weights n) (p : Rigid.Pair (Rigid.Site n))
    (D : Rigid.Site n → ℝ) (A : Square n)
    (hi : Function.Injective p.x) (hn : p.u ≠ p.v)
    (hc : diagonal (pathScale q) * difference p = A * diagonal (pathScale q))
    (u : ℝ) (hu : u ≠ 0) (a c : ℝ)
    (hd : ∀ i, D i = a * p.x i ^ 2 + u * p.x i + c) :
    Reflection D A (src p) (tgt p) := by
  have hscale (i j) : pathScale q i * difference p i j = A i j * pathScale q j := by
    have he := congrArg (fun M : Square n => M i j) hc
    simpa [diagonal_mul,mul_diagonal] using he
  have he (i : Edge p) : i.val ≠ p.endpt :=
    fun hi => i.property.ne ((p.fixed _).mpr hi).symm
  have he' (i : Edge p) : p.flip i.val ≠ p.endpt := by
    intro hx
    exact i.property.ne (by rw [← p.inv i.val,hx,p.flip_endpt,p.flip_endpt])
  have hz (i j : Rigid.Site n) (hij : i ≠ j) (hf : p.flip i ≠ j) :
      A i j = 0 := by
    apply mul_right_cancel₀ (pathScale_pos q j).ne'
    rw [← hscale,diff_off p hij,if_neg hf,mul_zero,zero_mul]
  have hdiag (i) (hx : p.x i ≠ 0) :
      A i i = (p.u*p.u-p.v*p.v) * (p.x i)⁻¹ := by
    apply mul_right_cancel₀ (pathScale_pos q i).ne'
    rw [← hscale,diff_diag p i hx,mul_comm]
  have hpos (i : Rigid.Site n) (h : i ≠ p.endpt) : 0 < A i (p.flip i) := by
    apply pos_of_mul_pos_left _ (pathScale_pos q (p.flip i)).le
    rw [← hscale,diff_off p (fun h' => h ((p.fixed _).mp h'.symm)),if_pos rfl]
    exact mul_pos (pathScale_pos q i) (amp_pos p _ h)
  refine ⟨u,p.u*p.u-p.v*p.v,fun i => p.x i.val,hu,?_,
    fun i => p.interior_ne_zero (he i),?_,fun i => i.property.ne,?_,?_,?_,?_,?_⟩
  · rw [← sq,← sq,sq_sub_sq]
    exact mul_ne_zero (add_pos p.hu p.hv).ne' (sub_ne_zero.mpr hn)
  · intro i j hij
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hij with h | h
    · exact Subtype.ext (hi h)
    · have h' := hi (h.trans (p.reflect _ (he j)).symm)
      have h'' : p.flip i.val = j.val := by rw [h',p.inv]
      have hlt : i.val < j.val := by simpa only [h''] using i.property
      rw [h'] at hlt
      exact (lt_asymm j.property hlt).elim
  · intro i j k hj ha hb
    rcases hj with rfl | rfl
    · exact hz _ _ ha.symm hb.symm
    · exact hz _ _ hb.symm (by rw [tgt,p.inv]; exact ha.symm)
  · intro j hj k hk
    apply hz _ _ hk.symm
    intro heq
    subst k
    rcases lt_or_gt_of_ne hk.symm with hl | hl
    · exact (hj ⟨j,hl⟩).1 rfl
    · exact (hj ⟨p.flip j,by rwa [p.inv]⟩).2 (p.inv _).symm
  · intro i
    rw [hd,hd,src,tgt,p.reflect _ (he i)]
    ring
  · intro i
    rw [src,tgt,hdiag _ (p.interior_ne_zero (he i)),hdiag _ (p.interior_ne_zero (he' i)),
      p.reflect _ (he i),inv_neg,div_eq_mul_inv]
    ring
  · intro i
    have h' := hpos _ (he' i)
    rw [p.inv] at h'
    exact mul_pos (hpos _ (he i)) h'

end SynchronousBinary.Tsirelson.AppendixA
