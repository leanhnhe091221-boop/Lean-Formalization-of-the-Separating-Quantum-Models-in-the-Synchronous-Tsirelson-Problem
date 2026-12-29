import SynchronousBinary.Tsirelson.BandInfinite
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Square-summable real coordinates and the maximal domain of (14.2).
All summations here are over the two-sided lattice. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixB
open Band
namespace Lattice
set_option maxHeartbeats 600000

abbrev Vec := ℤ → ℝ
def Sq (x : Vec) := Summable (fun i => (x i)^2)
def len (x : Vec) := ∑' i, (x i)^2
def dot (x y : Vec) := ∑' i, x i * y i
def Domain (x : Vec) := Sq x ∧ Sq (fun i => zeta i * x i)

variable {x y z : Vec}

theorem Sq.summable (h : Sq x) : Summable (fun i => (x i)^2) := h

theorem Sq.sm (h : Sq x) (r : ℝ) : Sq (r • x) := by
  simpa [Sq,mul_pow] using h.summable.mul_left (r^2)

theorem Sq.add (hx : Sq x) (hy : Sq y) : Sq (x+y) := by
  unfold Sq
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg _)
    _ ((hx.summable.add hy.summable).mul_left 2)
  intro i
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (x i - y i)]

theorem Sq.sub (hx : Sq x) (hy : Sq y) : Sq (x-y) := by
  simpa [sub_eq_add_neg] using hx.add (hy.sm (-1))

theorem Sq.shift (hx : Sq x) (k : ℤ) : Sq (fun i => x (i+k)) :=
  (Equiv.summable_iff (Equiv.addRight k)).mpr hx.summable

theorem Sq.less (hx : Sq x) (h : ∀ i, |y i| ≤ |x i|) : Sq y := by
  exact Summable.of_nonneg_of_le (fun i => sq_nonneg _)
    (fun i => sq_le_sq.mpr (h i)) hx.summable

theorem Sq.pair (hx : Sq x) (hy : Sq y) : Summable (fun i => x i * y i) := by
  apply Summable.of_norm_bounded (hx.summable.add hy.summable)
  intro i
  simp only [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [sq_nonneg (x i + y i),sq_nonneg (x i - y i)]

theorem len_nonneg (x : Vec) : 0 ≤ len x := tsum_nonneg (fun _ => sq_nonneg _)

theorem dot_self (x : Vec) : dot x x = len x := by simp [dot,len,sq]
theorem dot_comm (x y : Vec) : dot x y = dot y x := by simp [dot,mul_comm]
theorem dot_sm (a : ℝ) (x y : Vec) : dot (a • x) y = a * dot x y := by
  simp [dot,mul_assoc,tsum_mul_left]
theorem dot_smr (a : ℝ) (x y : Vec) : dot x (a • y) = a * dot x y := by
  rw [dot_comm,dot_sm,dot_comm y]
theorem len_sm (a : ℝ) (x : Vec) : len (a • x) = a^2 * len x := by
  rw [← dot_self,dot_sm,dot_smr,dot_self,sq,mul_assoc]

theorem dot_add (hx : Sq x) (hy : Sq y) (hz : Sq z) :
    dot (x+y) z = dot x z + dot y z := by
  simpa [dot,add_mul] using (hx.pair hz).tsum_add (hy.pair hz)
theorem dot_sub (hx : Sq x) (hy : Sq y) (hz : Sq z) :
    dot (x-y) z = dot x z - dot y z := by
  simpa [dot,sub_mul] using (hx.pair hz).tsum_sub (hy.pair hz)
theorem dot_addr (hx : Sq x) (hy : Sq y) (hz : Sq z) :
    dot x (y+z) = dot x y + dot x z := by
  rw [dot_comm,dot_add hy hz hx,dot_comm y,dot_comm z]
theorem dot_subr (hx : Sq x) (hy : Sq y) (hz : Sq z) :
    dot x (y-z) = dot x y - dot x z := by
  rw [dot_comm,dot_sub hy hz hx,dot_comm y,dot_comm z]

theorem len_add (hx : Sq x) (hy : Sq y) : len (x+y) = len x + len y + 2*dot x y := by
  rw [← dot_self,dot_add hx hy (hx.add hy),dot_addr hx hx hy,dot_addr hy hx hy,
    dot_self,dot_self,dot_comm y x]
  ring

theorem len_sub (hx : Sq x) (hy : Sq y) : len (x-y) = len x + len y - 2*dot x y := by
  rw [← dot_self,dot_sub hx hy (hx.sub hy),dot_subr hx hx hy,dot_subr hy hx hy,
    dot_self,dot_self,dot_comm y x]
  ring

theorem len_add_le (hx : Sq x) (hy : Sq y) : len (x+y) ≤ 2*(len x + len y) := by
  linarith only [len_add hx hy,len_sub hx hy,len_nonneg (x-y)]

theorem len_sub_le (hx : Sq x) (hy : Sq y) : len (x-y) ≤ 2*(len x + len y) := by
  linarith only [len_add hx hy,len_sub hx hy,len_nonneg (x+y)]

theorem Sq.point_bound (hx : Sq x) (i : ℤ) : x i ^ 2 ≤ len x := by
  simpa [len] using hx.summable.sum_le_tsum {i} (fun _ _ => sq_nonneg _)

theorem Sq.eq_zero (hx : Sq x) (h : len x ≤ 0) : x = 0 := by
  ext i
  exact sq_eq_zero_iff.mp (le_antisymm ((hx.point_bound i).trans h) (sq_nonneg _))

theorem Sq.len_pos (hx : Sq x) (hn : x ≠ 0) : 0 < len x :=
  lt_of_not_ge (fun h => hn (hx.eq_zero h))

theorem Domain.sm (h : Domain x) (r : ℝ) : Domain (r • x) := by
  refine ⟨h.1.sm r, ?_⟩
  simpa [Pi.smul_def,mul_left_comm r] using h.2.sm r

theorem Domain.add (hx : Domain x) (hy : Domain y) : Domain (x + y) := by
  exact ⟨hx.1.add hy.1, by simpa [Pi.add_def,mul_add] using hx.2.add hy.2⟩

theorem Domain.sub (hx : Domain x) (hy : Domain y) : Domain (x - y) := by
  exact ⟨hx.1.sub hy.1, by simpa [Pi.sub_def,mul_sub] using hx.2.sub hy.2⟩

theorem Domain.less (hx : Domain x) (h : ∀ i, |y i| ≤ |x i|) : Domain y := by
  refine ⟨hx.1.less h, hx.2.less ?_⟩
  intro i
  simp only [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem domain_finite (s : Finset ℤ) (h : ∀ i ∉ s, x i = 0) : Domain x :=
  ⟨summable_of_ne_finset_zero (s := s) (fun i hi => by simp [h i hi]),
   summable_of_ne_finset_zero (s := s) (fun i hi => by simp [h i hi])⟩

def fwd (k : ℤ) (c x : Vec) : Vec := fun i => c i * x (i+k)
def bwd (k : ℤ) (c x : Vec) : Vec := fun i => c (i-k) * x (i-k)
def far : Vec := fun _ => -(5/8)

theorem edge_le (i : ℤ) : |edge i| ≤ 5/2 := by unfold edge; split <;> norm_num
theorem far_le (i : ℤ) : |far i| ≤ 5/8 := by norm_num [far]

variable {c : Vec} {M : ℝ}
theorem Sq.fwd_sq (hx : Sq x) (k : ℤ) (hc : ∀ i, |c i| ≤ M) : Sq (fwd k c x) := by
  apply ((hx.shift k).sm M).less
  intro i
  simp only [fwd,Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right ((hc i).trans (le_abs_self _)) (abs_nonneg _)

theorem Sq.bwd_sq (hx : Sq x) (k : ℤ) (hc : ∀ i, |c i| ≤ M) : Sq (bwd k c x) := by
  rw [show bwd k c x = fwd (-k) (fun i => c (i-k)) x by ext; simp [bwd,fwd,sub_eq_add_neg]]
  exact hx.fwd_sq (-k) (fun i => hc (i-k))

theorem dot_bwd (x y c : Vec) (k : ℤ) : dot x (bwd k c y) = dot y (fwd k c x) := by
  unfold dot
  rw [← (Equiv.addRight k).tsum_eq]
  apply tsum_congr
  intro i
  simp only [bwd,fwd,Equiv.coe_addRight,add_sub_cancel_right]
  ring

theorem Sq.dot_fwd_le (hx : Sq x) (k : ℤ) (hc : ∀ i, |c i| ≤ M) :
    |dot x (fwd k c x)| ≤ M * len x := by
  have hm := (abs_nonneg _).trans (hc 0)
  have hsum := (hx.summable.add (hx.shift k).summable).mul_left (M/2)
  have he : (∑' i, M/2 * (x i ^ 2 + x (i+k) ^ 2)) = M * len x := by
    have hshift : (∑' i, x (i+k) ^ 2) = len x :=
      (Equiv.addRight k).tsum_eq (fun i => x i ^ 2)
    rw [tsum_mul_left,hx.summable.tsum_add (hx.shift k).summable,hshift]
    unfold len
    ring
  have hb (i : ℤ) : |x i * fwd k c x i| ≤ M/2 * (x i ^ 2 + x (i+k) ^ 2) := by
    simp only [fwd,abs_mul]
    calc
      _ = |c i| * (|x i| * |x (i+k)|) := by ring
      _ ≤ M * ((x i ^ 2 + x (i+k) ^ 2) / 2) := by
        apply mul_le_mul (hc i) _ (by positivity) hm
        nlinarith [sq_nonneg (|x i| - |x (i+k)|),sq_abs (x i),sq_abs (x (i+k))]
      _ = _ := by ring
  have hp := hx.pair (hx.fwd_sq k hc)
  unfold dot
  rw [← he,abs_le]
  refine ⟨?_,hp.tsum_le_tsum (fun i => (abs_le.mp (hb i)).2) hsum⟩
  rw [← tsum_neg]
  exact hsum.neg.tsum_le_tsum (fun i => (abs_le.mp (hb i)).1) hp

end Lattice
end SynchronousBinary.Tsirelson.AppendixB
