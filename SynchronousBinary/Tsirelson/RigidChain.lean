import SynchronousBinary.Tsirelson.RigidPair

/-! Explicit alternating pairings and physical symmetries of (7.1).
The hypotheses below capture the open inequalities for the physical block.
No exclusion of hyperplanes is needed for its existence or irreducibility. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid
open Matrix

abbrev Site (n : ℕ) := Fin (2*n+1)
variable {n : ℕ}

def leftFlip (i : Site n) : Site n :=
  ⟨if i.val % 2 = 0 then i.val-1 else i.val+1, by split <;> omega⟩

def rightFlip (i : Site n) : Site n :=
  ⟨if i.val % 2 = 1 then i.val-1 else min (i.val+1) (2*n), by split <;> omega⟩

lemma leftFlip_inv : Function.Involutive (@leftFlip n) := by
  intro i
  apply Fin.ext
  simp only [leftFlip]
  split_ifs <;> omega

lemma rightFlip_inv : Function.Involutive (@rightFlip n) := by
  intro i
  apply Fin.ext
  simp only [rightFlip]
  split_ifs <;> omega

lemma leftFlip_fixed (i : Site n) : leftFlip i = i ↔ i = 0 := by
  simp only [Fin.ext_iff,leftFlip,Fin.val_zero]
  split <;> omega

lemma rightFlip_fixed (i : Site n) : rightFlip i = i ↔ i = Fin.last (2*n) := by
  simp only [Fin.ext_iff,rightFlip,Fin.val_last]
  split <;> omega

def coord (a b : ℝ) (i : Site n) : ℝ :=
  if i.val % 2 = 0 then a - i.val*b else (i.val + 1 : ℝ)*b - a

lemma coord_left (a b : ℝ) (i : Site n) (hi : i ≠ 0) :
    coord a b (leftFlip i) = - coord a b i := by
  have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
  by_cases e : i.val % 2 = 0
  · have hv : (leftFlip i).val = i.val - 1 := by simp [leftFlip,e]
    have hodd : (leftFlip i).val % 2 ≠ 0 := by omega
    rw [coord,coord,if_neg hodd,if_pos e,hv,Nat.cast_sub (by omega : 1 ≤ i.val),Nat.cast_one]
    ring
  · have hv : (leftFlip i).val = i.val + 1 := by simp [leftFlip,e]
    have heven : (leftFlip i).val % 2 = 0 := by omega
    rw [coord,coord,if_pos heven,if_neg e,hv,Nat.cast_add,Nat.cast_one]
    ring

lemma coord_right (a b : ℝ) (i : Site n) (hi : i ≠ Fin.last (2*n)) :
    b - coord a b (rightFlip i) = -(b - coord a b i) := by
  have hi' : i.val ≠ 2*n := fun h => hi (Fin.ext h)
  by_cases e : i.val % 2 = 0
  · have hv : (rightFlip i).val = i.val + 1 := by
      dsimp [rightFlip]; split <;> omega
    have hodd : (rightFlip i).val % 2 ≠ 0 := by omega
    rw [coord,coord,if_neg hodd,if_pos e,hv,Nat.cast_add,Nat.cast_one]
    ring
  · have hv : (rightFlip i).val = i.val - 1 := by
      dsimp [rightFlip]; split <;> omega
    have heven : (rightFlip i).val % 2 = 0 := by omega
    rw [coord,coord,if_pos heven,if_neg e,hv,Nat.cast_sub (by omega : 1 ≤ i.val),Nat.cast_one]
    ring

def Interior (u v w z b : ℝ) (n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 2*n →
    if k % 2 = 0 then |u-v| < |u+v-k*b| ∧ |u+v-k*b| < u+v
    else |w-z| < |u+v-k*b| ∧ |u+v-k*b| < w+z

structure Weights (n : ℕ) where
  u : ℝ
  v : ℝ
  w : ℝ
  z : ℝ
  b : ℝ
  sign : ℝ
  hu : 0 < u
  hv : 0 < v
  hw : 0 < w
  hz : 0 < z
  hb : 0 < b
  unit_sign : sign ^ 2 = 1
  balance : ((2*n+1 : ℕ) : ℝ)*b = u+v+w+sign*z
  inside : Interior u v w z b n

namespace Weights
variable (p : Weights n)

def x : Site n → ℝ := coord (p.u + p.v) p.b

lemma noncentral (k : ℕ) (h : 0 < k) (ht : k ≤ 2*n) : p.u + p.v ≠ k*p.b := by
  have hh := p.inside k h ht
  apply sub_ne_zero.mp
  apply abs_pos.mp
  split at hh <;> exact (abs_nonneg _).trans_lt hh.1

lemma x_injective : Function.Injective p.x := by
  have same {i j : Site n} (h : (i.val:ℝ)*p.b = j.val*p.b) : i = j :=
    Fin.ext (Nat.cast_injective (mul_right_cancel₀ p.hb.ne' h))
  have opp {i j : Site n} (hi : i.val % 2 = 0) (hj : j.val % 2 ≠ 0)
      (h : p.u+p.v-i.val*p.b = (j.val+1:ℝ)*p.b - (p.u+p.v)) : False := by
    let k := (i.val+j.val+1)/2
    have hk : 0 < k := by dsimp [k]; omega
    have ht : k ≤ 2*n := by dsimp [k]; omega
    have hd : 2*k = i.val+j.val+1 := by dsimp [k]; omega
    have he : 2*(k:ℝ) = i.val+j.val+1 := by exact_mod_cast hd
    apply p.noncentral k hk ht
    nlinarith only [congrArg (· * p.b) he, h]
  intro i j he
  simp only [x,coord] at he
  split_ifs at he with hi hj hj
  · exact same (by linarith)
  · exact (opp hi hj he).elim
  · exact (opp hj hi he.symm).elim
  · exact same (by linarith)

def first : Pair (Site n) where
  u := p.u
  v := p.v
  sign := 1
  hu := p.hu
  hv := p.hv
  unit_sign := by norm_num
  x := p.x
  flip := leftFlip
  endpt := 0
  inv := leftFlip_inv
  fixed := leftFlip_fixed
  outer := by simp [x,coord]
  reflect := coord_left _ _
  inside := by
    intro i hi
    have hn : i.val ≠ 0 := fun he => hi (Fin.ext he)
    by_cases h : i.val % 2 = 0
    · have he := p.inside i.val (by omega) (by omega)
      rw [if_pos h] at he
      simpa only [x,coord,h,if_true] using he
    · have he := p.inside (i.val+1) (by omega) (by omega)
      rw [if_pos (by omega : (i.val+1)%2=0),Nat.cast_add,Nat.cast_one] at he
      rw [x,coord,if_neg h,abs_sub_comm ((i.val+1:ℝ)*p.b)]
      exact he

def second : Pair (Site n) where
  u := p.w
  v := p.z
  sign := p.sign
  hu := p.hw
  hv := p.hz
  unit_sign := p.unit_sign
  x := fun i => p.b - p.x i
  flip := rightFlip
  endpt := Fin.last (2*n)
  inv := rightFlip_inv
  fixed := rightFlip_fixed
  outer := by
    have he := p.balance
    rw [Nat.cast_add,Nat.cast_one] at he
    rw [x,coord,Fin.val_last,if_pos (by omega : (2*n)%2=0)]
    linarith
  reflect := coord_right _ _
  inside := by
    intro i hi
    have hn : i.val ≠ 2*n := fun he => hi (Fin.ext he)
    by_cases h : i.val % 2 = 0
    · have he := p.inside (i.val+1) (by omega) (by omega)
      rw [if_neg (by omega : (i.val+1)%2 ≠ 0),Nat.cast_add,Nat.cast_one] at he
      have ha : p.b - p.x i = -(p.u+p.v-(i.val+1:ℝ)*p.b) := by
        rw [x,coord,if_pos h]; ring
      rw [ha,abs_neg]
      exact he
    · have he := p.inside i.val (by omega) (by omega)
      rw [if_neg h] at he
      have ha : p.b - p.x i = p.u+p.v-i.val*p.b := by rw [x,coord,if_neg h]; ring
      rw [ha]
      exact he

theorem block_sum :
    (p.u • p.first.S + p.v • p.first.T) + (p.w • p.second.S + p.z • p.second.T) =
      p.b • (1 : Matrix (Site n) (Site n) ℝ) := by
  change (p.first.u • p.first.S + p.first.v • p.first.T) +
    (p.second.u • p.second.S + p.second.v • p.second.T) = _
  rw [p.first.sum_eq,p.second.sum_eq]
  change diagonal p.x + diagonal (fun i => p.b - p.x i) = _
  ext i j
  by_cases e : i = j <;> simp [e]

theorem block_traces :
    p.first.S.trace = 1 ∧ p.first.T.trace = 1 ∧ p.second.S.trace = 1 ∧
    p.second.T.trace = p.sign :=
  ⟨p.first.S_trace,p.first.T_trace,p.second.S_trace,p.second.T_trace⟩

theorem connected (i : Fin (2*n)) :
    0 < p.first.S i.castSucc i.succ ∨ 0 < p.second.S i.castSucc i.succ := by
  by_cases h : i.val % 2 = 0
  · right
    have he : p.second.flip i.castSucc = i.succ := by
      change rightFlip _ = _
      apply Fin.ext
      simp only [rightFlip,Fin.val_castSucc,Fin.val_succ]
      split <;> omega
    have hi : i.castSucc ≠ p.second.endpt := by
      change i.castSucc ≠ Fin.last (2*n)
      simp only [ne_eq,Fin.ext_iff,Fin.val_last,Fin.val_castSucc]
      omega
    simpa only [he] using p.second.S_edge hi
  · left
    have he : p.first.flip i.castSucc = i.succ := by
      change leftFlip _ = _
      apply Fin.ext
      simp [leftFlip,h]
    have hi : i.castSucc ≠ p.first.endpt := by
      change i.castSucc ≠ 0
      simp only [ne_eq,Fin.ext_iff,Fin.val_zero,Fin.val_castSucc]
      omega
    simpa only [he] using p.first.S_edge hi

end Weights
end SynchronousBinary.Tsirelson.Rigid
