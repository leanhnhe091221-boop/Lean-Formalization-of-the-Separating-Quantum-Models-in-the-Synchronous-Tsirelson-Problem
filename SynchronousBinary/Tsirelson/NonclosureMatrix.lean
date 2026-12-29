import SynchronousBinary.MatrixMomentConvexity
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Field

/-! Five matrix projections with prescribed rational scalar sum in [2,3).
Each of two pairs sums to a diagonal with entries 1 ± x. A permutation
turns their sum into two copies of a cyclic difference, so the fifth
projection is just the indicator of wraparound. -/

noncomputable section
namespace SynchronousBinary.Tsirelson
open Matrix
set_option maxHeartbeats 800000

private def twin {J : Type} [DecidableEq J] (x y : J → ℝ) :
    Matrix (J ⊕ J) (J ⊕ J) ℂ :=
  fromBlocks (diagonal fun i => (((1 + x i) / 2 : ℝ) : ℂ))
    (diagonal fun i => ((y i / 2 : ℝ) : ℂ))
    (diagonal fun i => ((y i / 2 : ℝ) : ℂ))
    (diagonal fun i => (((1 - x i) / 2 : ℝ) : ℂ))

private lemma twin_proj {J : Type} [Fintype J] [DecidableEq J] (x y : J → ℝ)
    (hxy : ∀ i, y i ^ 2 = 1 - x i ^ 2) :
    twin x y * twin x y = twin x y ∧ (twin x y)ᴴ = twin x y := by
  constructor
  · simp only [twin, fromBlocks_multiply, diagonal_mul_diagonal, diagonal_add]
    congr 1 <;> apply congrArg diagonal <;> funext i <;>
      norm_cast <;> nlinarith [hxy i]
  · simp [twin, fromBlocks_conjTranspose, diagonal_conjTranspose]

private lemma twin_pair {J : Type} [Fintype J] [DecidableEq J] (x : J → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ P Q : Matrix (J ⊕ J) (J ⊕ J) ℂ,
      (P * P = P ∧ Pᴴ = P) ∧ (Q * Q = Q ∧ Qᴴ = Q) ∧
      P + Q = diagonal (Sum.elim (fun i => (1 + x i : ℂ)) (fun i => (1 - x i : ℂ))) := by
  let y (i : J) := Real.sqrt (1 - x i ^ 2)
  have hy (i : J) : y i ^ 2 = 1 - x i ^ 2 :=
    Real.sq_sqrt (by nlinarith [(hx i).1,(hx i).2])
  refine ⟨twin x y, twin x (-y), twin_proj x y hy, twin_proj x (-y)
    (by intro i; simp [hy]), ?_⟩
  have hc (f : J → ℝ) : (fun i => ((f i / 2 : ℝ) : ℂ) + ((f i / 2 : ℝ) : ℂ)) =
      fun i => (f i : ℂ) := by funext i; push_cast; ring
  have h0 : (fun i => ((y i / 2 : ℝ) : ℂ) + (((-y) i / 2 : ℝ) : ℂ)) =
      fun _ => (0 : ℂ) := by funext i; simp; ring
  simp only [twin, fromBlocks_add, diagonal_add, h0, diagonal_zero, hc,
    fromBlocks_diagonal]
  apply congrArg diagonal
  funext i
  cases i <;> simp

section Cyclic
variable {d : ℕ} [NeZero d]

private def ramp (i : ZMod d) : ℝ := i.val / (d : ℝ)

private def carry (k i : ZMod d) : ℂ :=
  if i.val + k.val < d then 0 else 1

private lemma ramp_add (k i : ZMod d) :
    (ramp (i + k) : ℂ) - ramp i + carry k i = (ramp k : ℂ) := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  unfold ramp carry
  split
  · rename_i hi
    rw [ZMod.val_add_of_lt hi]
    push_cast
    ring
  · rename_i hi
    have hev : (i.val : ℂ) + (k.val : ℂ) = ((i + k).val : ℂ) + d := by
      exact_mod_cast ZMod.val_add_val_of_le (le_of_not_gt hi)
    push_cast
    field_simp
    linear_combination -hev

/-- Two copies of the cyclic ramp realize the prescribed scalar sum in size 2d. -/
theorem five_scalar_projections (k : ZMod d) :
    ∃ P : Fin 5 → Matrix (ZMod d ⊕ ZMod d) (ZMod d ⊕ ZMod d) ℂ,
      (∀ i, P i * P i = P i ∧ (P i)ᴴ = P i) ∧
      ∑ i, P i = (((2 + k.val / (d : ℝ) : ℝ) : ℂ)) • 1 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hx (i : ZMod d) : 0 ≤ ramp i ∧ ramp i ≤ 1 := by
    unfold ramp
    refine ⟨by positivity, (div_le_iff₀ hd).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast (ZMod.val_lt i).le
  obtain ⟨P,Q,hP,hQ,hPQ⟩ := twin_pair ramp hx
  let e := (Equiv.sumCongr (Equiv.subRight k) (Equiv.addRight k)).trans
    (Equiv.sumComm _ _)
  let z : ZMod d ⊕ ZMod d → ℂ := Sum.elim (fun i => carry k (i-k)) (carry k)
  have hz : diagonal z * diagonal z = diagonal z ∧ (diagonal z)ᴴ = diagonal z := by
    rw [diagonal_mul_diagonal, diagonal_conjTranspose]
    constructor <;> apply congrArg diagonal <;> funext i <;> cases i <;>
      simp [z,carry]
  let T := ![P,Q,P.submatrix e e,Q.submatrix e e,diagonal z]
  refine ⟨T,?_,?_⟩
  · intro i
    have hs (A : Matrix (ZMod d ⊕ ZMod d) (ZMod d ⊕ ZMod d) ℂ)
        (hA : A * A = A ∧ Aᴴ = A) :
        A.submatrix e e * A.submatrix e e = A.submatrix e e ∧
        (A.submatrix e e)ᴴ = A.submatrix e e := by
      rw [submatrix_mul_equiv, hA.1, conjTranspose_submatrix, hA.2]
      exact ⟨rfl,rfl⟩
    fin_cases i
    · exact hP
    · exact hQ
    · exact hs P hP
    · exact hs Q hQ
    · exact hz
  · rw [Fin.sum_univ_five]
    change P + Q + P.submatrix e e + Q.submatrix e e + diagonal z = _
    have hPQ' : P.submatrix e e + Q.submatrix e e = (P + Q).submatrix e e := rfl
    rw [add_assoc (P + Q),hPQ',hPQ,submatrix_diagonal_equiv,diagonal_add,diagonal_add,
      ← diagonal_one, ← diagonal_smul]
    apply congrArg diagonal
    funext v
    change _ = (((2 + ramp k : ℝ) : ℂ)) * 1
    push_cast
    rcases v with i|i
    · change (1 + (ramp i : ℂ)) + (1 - (ramp (i-k) : ℂ)) + carry k (i-k) = _
      have h := ramp_add k (i-k)
      rw [sub_add_cancel] at h
      linear_combination h
    · change (1 - (ramp i : ℂ)) + (1 + (ramp (i+k) : ℂ)) + carry k i = _
      linear_combination ramp_add k i

end Cyclic

theorem scalar_sum_moments {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {a : ℝ} {P : Fin 5 → Matrix J J ℂ} (hp : ∀ i, P i * P i = P i ∧ (P i)ᴴ = P i)
    (hs : ∑ i, P i = (a : ℂ) • 1) :
    ∃ m : Moments (Fin 5), MatrixRealizable m ∧
      ∑ i, m i i = a ∧ ∑ i, ∑ j, m i j = a ^ 2 := by
  have hd : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  refine ⟨_, matrixRealizable_of_finite_index P Fintype.card_pos hp, ?_, ?_⟩
  · simp only [fun i => (hp i).1, ← Finset.sum_div, ← Complex.re_sum, ← trace_sum,
      hs, trace_smul, trace_one, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.natCast_re]
    exact mul_div_cancel_right₀ _ hd
  · simp only [← Finset.sum_div, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul_sum,
      hs, smul_mul_assoc, one_mul, trace_smul, trace_one, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.natCast_re]
    rw [← mul_assoc, mul_div_cancel_right₀ _ hd, sq]

theorem five_rational_moments (k d : ℕ) (hk : k < d) :
    ∃ m : Moments (Fin 5), MatrixRealizable m ∧
      ∑ i, m i i = 2 + k / (d : ℝ) ∧
      ∑ i, ∑ j, m i j = (2 + k / (d : ℝ)) ^ 2 := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨P,hp,hs⟩ := five_scalar_projections (k : ZMod d)
  rw [ZMod.val_natCast_of_lt hk] at hs
  exact scalar_sum_moments hp hs

end SynchronousBinary.Tsirelson
