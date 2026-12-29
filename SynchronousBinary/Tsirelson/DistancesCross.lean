import SynchronousBinary.Tsirelson.DistancesAmplitude
import SynchronousBinary.Tsirelson.DistancesSkewWindow

/-! Finite skew term of the chain Hessian, reduced to the upper band. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band.Distances
open Filter Topology Matrix Response Partial
open Rigid (Site)
set_option maxHeartbeats 1200000
variable {n d : ℕ}

def vel (Y : Mat d) (i : Fin d) := p Y i.val - q Y i.val

theorem vel_diag (Y : Mat d) : chainP Y - chainQ Y = diagonal (vel Y) := by
  rw [eq_p,eq_q,diagonal_sub]
  rfl

theorem vel_diff (Y : Mat d) (i l j : Fin d)
    (hl : i.val+1 = l.val) (hj : i.val+2 = j.val) :
    vel Y j - vel Y i =
      (if i.val%2 = 0 then -1 else 1) * (Y i i + 2*Y l l + Y j j) := by
  have ha : acc Y l.val = Y i i + acc Y i.val := by rw [← hl,acc_step]
  have hb : acc Y j.val = Y l l + acc Y l.val := by rw [show j.val=l.val+1 by omega,acc_step]
  simp only [vel,p,q,acc_step,hb,ha]
  split_ifs <;> first | omega | ring

theorem x_diff (i j : Site n) (h : i.val+2=j.val) :
    xPhys j - xPhys i = (if i.val%2 = 0 then -1 else 1) * (2*bPhys n) := by
  simp only [xPhys, Rigid.coord, ← h,show (i.val+2)%2=i.val%2 by omega]
  split <;> push_cast <;> ring

def cross (x y : Site n → ℝ) (i j : Site n) :=
  let V := vel (vecMulVec y y)
  coupling n i j * (bPhys n * (x i * x j / (xPhys j - xPhys i)) * (V j - V i))

theorem cross_symm (x y : Site n → ℝ) (i j : Site n) : cross x y j i = cross x y i j := by
  dsimp only [cross]
  rw [coupling_symm i j,mul_comm (x j),← neg_sub (xPhys j),div_neg,
      ← neg_sub (vel (vecMulVec y y) j)]
  ring

theorem cross_upper (x y : Site n → ℝ) (k : ℕ) (i l j : Site n)
    (hl : i.val+1=l.val) (hj : i.val+2=j.val) :
    cross x y i j =
      weightedSkew (amplitude n k) (shifted x k) (shifted y k) ((i.val:ℤ)-k) := by
  dsimp only [cross,weightedSkew]
  rw [shifted_eq x _ _ i (by omega),shifted_eq x _ _ j (by omega),
      shifted_eq y _ _ i (by omega),shifted_eq y _ _ l (by omega),
      shifted_eq y _ _ j (by omega),coupling_upper _ _ hj,
      vel_diff _ _ _ _ hl hj,x_diff _ _ hj]
  simp only [amplitude,vecMulVec_apply, Int.cast_sub, Int.cast_natCast,
    add_sub_cancel]
  have hb := bPhys_pos n
  split <;> field_simp

def upper (x y : Site n → ℝ) (i j : Site n) :=
  if i.val + 2 = j.val then cross x y i j else 0

theorem cross_sum (x y : Site n → ℝ) :
    ∑ i, ∑ j, cross x y i j = 2 * ∑ i, ∑ j, upper x y i j := by
  have he (i j) : cross x y i j = upper x y i j + upper x y j i := by
    unfold upper
    rw [cross_symm x y i j]
    split_ifs with h h'
    · omega
    · rw [add_zero]
    · rw [zero_add]
    · simp [cross,coupling_off i j h (by omega)]
  simp_rw [he, Finset.sum_add_distrib]
  rw [two_mul (∑ i, ∑ j, upper x y i j)]
  congr 1
  exact Finset.sum_comm

theorem upper_hasSum (x y : Site n → ℝ) (k : ℕ) :
    HasSum (weightedSkew (amplitude n k) (shifted x k) (shifted y k))
      (∑ i, ∑ j, upper x y i j) := by
  let e : Site n → ℤ := fun i => (i.val:ℤ)-k
  have he : Function.Injective e := by
    intro i j h
    simp [e] at h
    exact Fin.ext h
  refine (he.hasSum_iff ?_).mp ?_
  · intro i hi
    have hz : shifted x k i = 0 := by
      unfold shifted
      split
      · exfalso
        refine hi ⟨⟨((k:ℤ)+i).toNat,by omega⟩,?_⟩
        simp only [e]
        omega
      · rfl
    simp [weightedSkew,hz]
  · apply (hasSum_fintype (fun i => ∑ j, upper x y i j)).congr_fun
    intro i
    simp only [Function.comp_apply,e]
    by_cases h : i.val+2 < 2*n+1
    · let l : Site n := ⟨i.val+1,by omega⟩
      let j : Site n := ⟨i.val+2,h⟩
      rw [Finset.sum_eq_single j]
      · rw [upper,if_pos (show i.val+2 = j.val by rfl),cross_upper x y k i l j rfl rfl]
      · intro r _ hr
        exact if_neg fun e => hr (Fin.ext e.symm)
      · simp
    · have hz : shifted x k ((i.val:ℤ)-k+2) = 0 := by
        unfold shifted
        rw [dif_neg (by omega)]
      rw [Finset.sum_eq_zero (fun j _ => show upper x y i j = 0 from if_neg (by omega))]
      simp [weightedSkew,hz]

end SynchronousBinary.Tsirelson.Band.Distances
