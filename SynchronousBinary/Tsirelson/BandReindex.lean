import SynchronousBinary.Tsirelson.BandInverse
import SynchronousBinary.Tsirelson.BandParameters
import SynchronousBinary.Tsirelson.AppendixB2Form

/-! Write the finite chain in the order of its half-integer diagonal,
indexed by r = ξ - 1/2. The two matchings become r ↦ -1-r and r ↦ 1-r,
and the two-step terms become translations by two. -/
noncomputable section
set_option maxHeartbeats 950000
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology Matrix Rigid
open AppendixB (zig)
set_option backward.isDefEq.respectTransparency false
variable {m : ℕ}

def idx (i : Fin (dim m)) : ℤ := zig ((i.val:ℤ) - 2*m)

theorem zig_inv (i : ℤ) : zig (zig i) = i := by
  unfold zig
  split_ifs <;> omega

def perm : ℤ ≃ ℤ := ⟨zig,zig,zig_inv,zig_inv⟩

theorem idx_inj : Function.Injective (@idx m) := by
  intro i j h
  exact Fin.ext (by have e := congrArg zig h; simp only [idx,zig_inv] at e; omega)

theorem idx_range (r : ℤ) : r ∈ Set.range (@idx m) ↔ -(2*m:ℤ) ≤ r ∧ r ≤ 2*m := by
  constructor
  · rintro ⟨i,rfl⟩
    have hi := i.isLt
    unfold dim at hi
    simp only [idx,zig]
    split <;> omega
  · intro h
    have hu : -(2*m:ℤ) ≤ zig r ∧ zig r ≤ 2*m := by unfold zig; split <;> omega
    refine ⟨⟨((2*m:ℤ)+zig r).toNat,by unfold dim; omega⟩,?_⟩
    exact (congrArg zig (show (((2*m:ℤ)+zig r).toNat:ℤ)-2*m = zig r by omega)).trans (zig_inv r)


theorem idx_formula (i : Fin (dim m)) :
    idx i = if i.val % 2 = 0 then (2*m:ℤ) - i.val else (i.val:ℤ)-2*m := by
  unfold idx zig
  split_ifs <;> omega

theorem xPhys_idx (i : Fin (dim m)) :
    xPhys (n:=2*m) i = bPhys (2*m) * ((idx i:ℝ)+1/2) := by
  have h : 2 = bPhys (2*m) * (2*(m:ℝ)+1/2) := by
    unfold bPhys size
    push_cast
    field_simp
    ring
  rw [idx_formula]; unfold xPhys coord
  split_ifs <;> push_cast <;> linarith

def read (x : Fin (dim m) → ℝ) (r : ℤ) := shifted x (2*m) (zig r)

theorem read_idx (x : Fin (dim m) → ℝ) (i : Fin (dim m)) : read x (idx i) = x i := by
  rw [read,idx,zig_inv]
  exact shifted_eq _ _ _ _ (by omega)

theorem read_sq (x : Fin (dim m) → ℝ) (a : ℤ) :
    HasSum (fun i => read x (a+i) ^ 2) (∑ j, x j ^ 2) := by
  have h := (Equiv.addLeft a).hasSum_iff.mpr (perm.hasSum_iff.mpr (shift_square x (2*m)))
  simpa only [Function.comp_def,perm,Equiv.coe_fn_mk,Equiv.coe_addLeft,read] using h

theorem read_bound (x : Fin (dim m) → ℝ) (a : ℤ) {B : ℝ}
    (h : ∑ j, x j ^ 2 ≤ B ^ 2) : |read x a| ≤ |B| := shift_bound x _ _ h

def lf (i : Fin (dim m)) : Fin (dim m) := leftFlip (n:=2*m) i
def rf (i : Fin (dim m)) : Fin (dim m) := rightFlip (n:=2*m) i

theorem idx_lf (i : Fin (dim m)) (h : idx i < (2*m:ℤ)) :
    idx (lf i) = -1 - idx i := by
  rw [idx_formula] at h
  rw [idx_formula,idx_formula]
  simp only [lf,leftFlip]
  split_ifs at * <;> omega

theorem idx_rf (i : Fin (dim m)) (h : -(2*m:ℤ) < idx i) :
    idx (rf i) = 1 - idx i := by
  rw [idx_formula] at h
  have hi := i.isLt
  unfold dim at hi
  rw [idx_formula,idx_formula]
  simp only [rf,rightFlip]
  split_ifs at * <;> omega


def wt (m : ℕ) (i : ℤ) := Real.sqrt (4 - (bPhys (2*m)*((i:ℝ)+1/2))^2)
def wr (m : ℕ) (i : ℤ) := Real.sqrt (4 - (bPhys (2*m)*(1/2-(i:ℝ)))^2)

theorem wt_bound (m : ℕ) (i : ℤ) : |wt m i| ≤ 2 := by
  rw [wt,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
  exact ⟨by norm_num, by nlinarith [sq_nonneg (bPhys (2*m)*((i:ℝ)+1/2))]⟩

theorem wr_bound (m : ℕ) (i : ℤ) : |wr m i| ≤ 2 := by
  rw [wr,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
  exact ⟨by norm_num, by nlinarith [sq_nonneg (bPhys (2*m)*(1/2-(i:ℝ)))]⟩

theorem mul_T (x : Fin (dim m) → ℝ) (i : Fin (dim m)) :
    (TPhys (2*m) *ᵥ x) i = wt m (idx i) * x (lf i) := by
  simp only [Matrix.mulVec,dotProduct,TPhys_apply,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [xPhys_idx i]
  rfl

theorem mul_R (x : Fin (dim m) → ℝ) (i : Fin (dim m)) :
    (RPhys (2*m) *ᵥ x) i = wr m (idx i) * x (rf i) := by
  simp only [Matrix.mulVec,dotProduct,RPhys_apply,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [xPhys_idx i,show bPhys (2*m) - bPhys (2*m)*((idx i:ℝ)+1/2) =
    bPhys (2*m)*(1/2-(idx i:ℝ)) by ring]
  rfl


def params (L : ℝ) (m : ℕ) := selected (bPhys (2*m)) (1/scale L m)

def coeffT (L : ℝ) (m : ℕ) :=
  (params L m).p / (bPhys (2*m) * (params L m).lam)
def coeffR (L : ℝ) (m : ℕ) :=
  (params L m).q / (bPhys (2*m) * (params L m).lam)
def coeffH (L : ℝ) (m : ℕ) :=
  (params L m).h / ((bPhys (2*m))^2 * (params L m).lam)

def op (L : ℝ) (m : ℕ) : Mat (dim m) :=
  (bPhys (2*m) * (params L m).lam)⁻¹ • (params L m).K (2*m)

def corr (L : ℝ) (x : Fin (dim m) → ℝ) (i : Fin (dim m)) :=
  coeffT L m * (wt m (idx i) * x (lf i)) +
  coeffR L m * (wr m (idx i) * x (rf i)) -
  coeffH L m / 2 * (wt m (idx i) * (wr m (idx (lf i)) * x (rf (lf i))) +
    wr m (idx i) * (wt m (idx (rf i)) * x (lf (rf i))))

def good (L : ℝ) (m : ℕ) : Prop :=
  0 < (params L m).lam ∧
    ((params L m).lam + (params L m).nu)/(2*(params L m).lam) = 1/scale L m

theorem good_eventually {L : ℝ} (hl : 0 < L) : ∀ᶠ m in atTop, good L m :=
  (physical_parameters hl).exact_eq.mono fun _ h => ⟨h.1,h.2.1⟩


theorem op_formula {L : ℝ} (hg : good L m) (x : Fin (dim m) → ℝ) (i : Fin (dim m)) :
    (op L m *ᵥ x) i = profile (scale L m) ((idx i:ℝ)+1/2) * x i + corr L x i := by
  have hb := bPhys_pos (2*m)
  have hl := hg.1
  simp only [op,Param.K,Response.multiplier,Matrix.smul_mulVec,Matrix.add_mulVec,
    Matrix.sub_mulVec,← Matrix.mulVec_mulVec,Pi.smul_apply,smul_eq_mul,Pi.add_apply,
    Pi.sub_apply,DPhys,mulVec_diagonal,mul_T,mul_R,xPhys_idx]
  unfold profile corr coeffT coeffR coeffH
  rw [show ((idx i:ℝ)+1/2)^2 / scale L m =
      ((idx i:ℝ)+1/2)^2 * (1 / scale L m) by ring,← hg.2]
  field_simp
  ring

theorem corr_local (L : ℝ) (x : Fin (dim m) → ℝ) (i : Fin (dim m))
    (hi : |idx i| + 2 ≤ 2*m) :
    corr L x i = coeffT L m * (wt m (idx i) * read x (-1-idx i)) +
      coeffR L m * (wr m (idx i) * read x (1-idx i)) -
      coeffH L m / 2 * (wt m (idx i) * (wr m (-1-idx i) * read x (idx i + 2)) +
        wr m (idx i) * (wt m (1-idx i) * read x (idx i - 2))) := by
  have hm := le_abs_self (idx i)
  have hn := neg_le_abs (idx i)
  have hl := idx_lf i (by omega)
  have hr := idx_rf i (by omega)
  have hrl : idx (rf (lf i)) = idx i + 2 := by rw [idx_rf (lf i) (by omega),hl]; omega
  have hlr : idx (lf (rf i)) = idx i - 2 := by rw [idx_lf (rf i) (by omega),hr]; omega
  rw [corr,← hl,← hr,← hrl,← hlr,read_idx,read_idx,read_idx,read_idx]

end SynchronousBinary.Tsirelson.Band

