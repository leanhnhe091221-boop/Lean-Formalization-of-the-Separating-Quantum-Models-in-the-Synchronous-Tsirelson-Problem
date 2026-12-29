import SynchronousBinary.Tsirelson.WordGenerator

/-! Coordinates and normalization of the diagonal lift in (9.8). -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Generator
open Matrix Response
open Rigid (Site)
open Physical (realW realS)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
variable {n : ℕ} (w : Rigid.Weights n)

theorem left_difference (a b : Site n) :
    let X : Rigid.Mat n := single a a 1 - single b b 1
    realW w 0 • bracket (T w 0 X) (realS w 0) +
      realW w 1 • bracket (T w 1 X) (realS w 1) =
      Band.chainP X := by
  apply left_diagonal
  simp

theorem left_difference_apply (a b i j : Site n) :
    let X : Rigid.Mat n := single a a 1 - single b b 1
    (realW w 0 • bracket (T w 0 X) (realS w 0) +
      realW w 1 • bracket (T w 1 X) (realS w 1)) i j =
      if i = j then
        if i.val % 2 = 1 then (if a ≤ i then 1 else 0) - (if b ≤ i then 1 else 0)
        else -((if a < i then 1 else 0) - (if b < i then 1 else 0))
      else 0 := by
  dsimp only
  rw [left_difference]
  simp [Band.chainP,diagonal_apply,Matrix.single_apply,Finset.sum_sub_distrib]

theorem right_diagonal (X : Rigid.Mat n) (hX : X.trace = 0)
    (hd : diagonal X.diag = X) :
    realW w 2 • bracket (T w 2 X) (realS w 2) +
      realW w 3 • bracket (T w 3 X) (realS w 3) =
      Band.chainQ X := by
  rw [right_sum,centered_of_trace hX,hd,sub_self,add_zero,Band.chainQ,← leftVel_diag]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [rightVel]
  · simp [hij]

theorem right_offdiag (X : Rigid.Mat n) (hX : ∀ i, X i i = 0) :
    realW w 2 • bracket (T w 2 X) (realS w 2) +
      realW w 3 • bracket (T w 3 X) (realS w 3) = X := by
  have hd : X.diag = 0 := by ext i; simp [hX]
  have ht : X.trace = 0 := by simp [trace,hX]
  have hq : rightVel n X = 0 := by
    ext i
    simp [rightVel,leftVel,Band.chainP,hX]
  rw [right_sum,centered_of_trace ht,hq,hd]
  simp

namespace Edge
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Rigid.Pair ι) {a : ι → ℝ}

theorem anti_S (ha : ∀ i, a (p.flip i) = -a i) :
    p.S * row p a = -(row p a * p.S) := by
  ext i j
  rw [p.S_mul,Matrix.neg_apply,row_mul,p.S_apply]
  simp only [row,of_apply,p.g_flip,ha]
  by_cases hi : i = p.endpt
  · subst i
    have h := ha p.endpt
    rw [p.flip_endpt] at h
    have h0 : a p.endpt = 0 := by linarith
    simp [h0]
  rw [p.f_flip hi]
  split_ifs <;> ring

theorem anti_D (ha : ∀ i, a (p.flip i) = -a i) :
    p.D * row p a = -(row p a * p.D) := by
  ext i j
  simp only [Rigid.Pair.D,Matrix.neg_apply,diagonal_mul,mul_diagonal,row,of_apply]
  split_ifs with h
  · subst j
    by_cases hi : i = p.endpt
    · subst i
      have h := ha p.endpt
      rw [p.flip_endpt] at h
      have h0 : a p.endpt = 0 := by linarith
      simp [h0]
    rw [p.reflect _ hi]
    ring
  · simp

theorem anti_T (ha : ∀ i, a (p.flip i) = -a i) :
    p.T * row p a = -(row p a * p.T) := by
  rw [Rigid.Pair.T,smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,smul_mul_assoc,
    mul_smul_comm,anti_D p ha,anti_S p ha]
  module

theorem anti_pair {h : ι → ℝ} (he : ∀ i, h (p.flip i) = -h i) :
    p.S * (A p h + B p h) = -((A p h + B p h) * p.S) ∧
    p.T * B p h = -(B p h * p.T) := by
  constructor
  · change p.S * (row p (relative p h) + row p (common p h)) = _
    rw [mul_add,add_mul,anti_S p (relative_flip p he),anti_S p (common_flip p he),neg_add]
    rfl
  · exact anti_T p (common_flip p he)
end Edge

theorem J_diagonal (X : Rigid.Mat n) (hd : diagonal X.diag = X) : J w X = 0 := by
  ext i j
  rw [← hd]
  by_cases hij : i = j <;> simp [J,hij]

theorem T_diagonal_anti (i : Fin 4) (X : Rigid.Mat n) (hd : diagonal X.diag = X) :
    realS w i * T w i X = -(T w i X * realS w i) := by
  have hl := Edge.anti_pair w.first (leftVel_flip w (centered n X))
  have hr := Edge.anti_pair w.second (rightVel_flip w (centered n X) (trace_centered X))
  fin_cases i
  · exact hl.1
  · exact hl.2
  · change realS w 2 * T w 2 X = -(T w 2 X * realS w 2)
    rw [T₂,J_diagonal w X hd,add_zero]
    exact hr.1
  · change realS w 3 * T w 3 X = -(T w 3 X * realS w 3)
    rw [T₃,J_diagonal w X hd,add_zero]
    exact hr.2

/-- On diagonal inputs the skew generator equals half the tangent times the symmetry. -/
theorem T_diagonal (i : Fin 4) (X : Rigid.Mat n) (hd : diagonal X.diag = X) :
    T w i X = (1/2 : ℝ) • (bracket (T w i X) (realS w i) * realS w i) := by
  rw [bracket,T_diagonal_anti w i X hd,sub_neg_eq_add,add_mul,mul_assoc,
    Physical.realS_sq,mul_one]
  module

end SynchronousBinary.Tsirelson.Word.Generator
