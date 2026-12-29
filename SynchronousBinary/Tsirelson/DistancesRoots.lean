import SynchronousBinary.Tsirelson.Distances

/-! The physical grid has mesh b. Every nonzero amplitude of the
alternating matchings is bounded below by √b, including at the endpoints. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band.Distances
open Matrix Response
open Rigid (Site leftFlip rightFlip)
set_option maxHeartbeats 1000000

variable {n d : ℕ}

def gridSlot (i : Site n) : ℕ := if i.val % 2 = 0 then i.val else 2*n-i.val

theorem grid_le (i : Site n) : gridSlot i ≤ 2*n := by unfold gridSlot; split <;> omega

theorem grid_size (n : ℕ) : (2*(n:ℝ)+1)*bPhys n = 4 := by
  unfold bPhys Rigid.size
  push_cast
  field_simp

theorem grid_left (i : Site n) : xPhys i = 2 - (gridSlot i : ℝ)*bPhys n := by
  unfold xPhys Rigid.coord gridSlot
  split
  · rfl
  · rw [Nat.cast_sub (by omega : i.val ≤ 2*n)]
    push_cast
    linear_combination grid_size n

theorem grid_right (i : Site n) :
    bPhys n - xPhys i = 2 - ((2*n-gridSlot i : ℕ):ℝ)*bPhys n := by
  rw [grid_left, Nat.cast_sub (grid_le i)]
  push_cast
  linear_combination grid_size n

theorem mesh_gap {i j : Site n} (h : i ≠ j) : bPhys n ≤ |xPhys j - xPhys i| := by
  have hij : gridSlot i ≠ gridSlot j := by
    intro he
    apply h
    apply xPhys_injective n
    rw [grid_left, grid_left, he]
  rw [grid_left,grid_left,le_abs]
  rcases lt_or_gt_of_ne hij with hi | hi
  · have hi' : (gridSlot i:ℝ) + 1 ≤ gridSlot j := by exact_mod_cast hi
    right
    linarith [mul_le_mul_of_nonneg_right hi' (bPhys_pos n).le]
  · have hi' : (gridSlot j:ℝ) + 1 ≤ gridSlot i := by exact_mod_cast hi
    left
    linarith [mul_le_mul_of_nonneg_right hi' (bPhys_pos n).le]

theorem root_bound {k : ℕ} (hk : k ≤ 2*n) {x c : ℝ}
    (hx : x = 2 - (k:ℝ)*bPhys n) (hc : |c| ≤ 1) :
    |bPhys n * (-(x*c) / Real.sqrt (4-x^2))| ≤ 2 * Real.sqrt (bPhys n) := by
  have hb := bPhys_pos n
  by_cases h : k = 0
  · subst k
    subst x
    norm_num
  have hlo : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hhi : (k:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hk
  have ha : |x| ≤ 2 - bPhys n := by
    rw [abs_le]
    constructor <;> linarith [grid_size n, mul_le_mul_of_nonneg_right hhi hb.le,
      mul_le_mul_of_nonneg_right hlo hb.le]
  have hrad : bPhys n ≤ 4-x^2 := by
    nlinarith [sq_abs x,abs_nonneg x]
  have hr := Real.sqrt_le_sqrt hrad
  rw [abs_mul,abs_of_pos hb,abs_div,abs_neg,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
    ← mul_div_assoc,div_le_iff₀ (Real.sqrt_pos.mpr (hb.trans_le hrad))]
  calc
    _ ≤ bPhys n * (2 * 1) := mul_le_mul_of_nonneg_left
      (mul_le_mul (by linarith) hc (abs_nonneg _) (by norm_num)) hb.le
    _ = 2 * Real.sqrt (bPhys n) * Real.sqrt (bPhys n) := by
      rw [mul_assoc,Real.mul_self_sqrt hb.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

structure Sparse (φ : Fin d → Fin d) (M : ℝ) (A : Mat d) : Prop where
  inj : Function.Injective φ
  pos : 0 ≤ M
  off : ∀ i j, φ i ≠ j → A i j = 0
  bound : ∀ i, |A i (φ i)| ≤ M

variable {φ ψ : Fin d → Fin d} {M N : ℝ} {A B : Mat d}

theorem Sparse.mul_apply (hA : Sparse φ M A) (C : Mat d) (i j : Fin d) :
    (A * C) i j = A i (φ i) * C (φ i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (φ i)]
  · intro k _ h
    rw [hA.off i k h.symm, zero_mul]
  · simp

theorem Sparse.mul (hA : Sparse φ M A) (hB : Sparse ψ N B) :
    Sparse (ψ ∘ φ) (M*N) (A*B) := by
  refine ⟨hB.inj.comp hA.inj, mul_nonneg hA.pos hB.pos, ?_, ?_⟩
  · intro i j h
    rw [hA.mul_apply, hB.off _ _ h, mul_zero]
  · intro i
    rw [hA.mul_apply, abs_mul]
    exact mul_le_mul (hA.bound _) (hB.bound _) (abs_nonneg _) hA.pos

def Controlled (x : Fin d → ℝ) (A : Mat d) := ∀ i j, |A i j| ≤ |x i * x j|

theorem controlled_outer (x : Fin d → ℝ) : Controlled x (vecMulVec x x) :=
  fun _ _ => le_rfl

theorem Sparse.trace_bound (hA : Sparse φ M A) {x : Fin d → ℝ}
    (hx : ∑ i, x i ^ 2 = 1) (hB : Controlled x B) : |trace (A*B)| ≤ M := by
  have he : Function.Bijective φ := Finite.injective_iff_bijective.mp hA.inj
  have hsum : ∑ i, x (φ i) ^ 2 = 1 :=
    (Equiv.sum_comp (Equiv.ofBijective φ he) (fun i => x i ^ 2)).trans hx
  simp only [trace, diag, hA.mul_apply]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ i, M * ((x (φ i) ^ 2 + x i ^ 2)/2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      refine mul_le_mul (hA.bound _) ((hB _ _).trans ?_) (abs_nonneg _) hA.pos
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x (φ i) - x i),sq_nonneg (x (φ i) + x i)]
    _ = _ := by
      rw [← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib,hsum,hx]
      ring

theorem Sparse.bracket_bound (hA : Sparse φ M A) (hB : Sparse ψ N B)
    {x : Fin d → ℝ} {C : Mat d} (hx : ∑ i, x i ^ 2 = 1) (hC : Controlled x C) :
    |trace (A * bracket C B)| ≤ 2*M*N := by
  rw [bracket, mul_sub, ← mul_assoc, ← mul_assoc, trace_sub, trace_mul_comm (A*C),
    ← mul_assoc]
  exact (abs_sub _ _).trans (by linarith only [(hB.mul hA).trace_bound hx hC, (hA.mul hB).trace_bound hx hC])

theorem controlled_J (x : Site n → ℝ) :
    Controlled x (bPhys n • chainJ (DPhys n) (vecMulVec x x)) := by
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul, chainJ, Matrix.of_apply, DPhys,
    diagonal_apply_eq,vecMulVec_apply]
  by_cases h : i = j
  · subst j
    simp [mul_self_nonneg]
  have hg := mesh_gap h
  rw [abs_mul,abs_of_pos (bPhys_pos n),abs_div,← mul_div_assoc,
    div_le_iff₀ ((bPhys_pos n).trans_le hg),mul_comm]
  exact mul_le_mul_of_nonneg_left hg (abs_nonneg _)

theorem sparse_T (n : ℕ) : Sparse leftFlip 2 (TPhys n) := by
  refine ⟨Rigid.leftFlip_inv.injective, by norm_num, ?_, ?_⟩
  · intro i j h
    rw [TPhys_apply,if_neg h]
  · intro i
    rw [TPhys_apply,if_pos rfl,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (xPhys i)]⟩)

theorem sparse_R (n : ℕ) : Sparse rightFlip 2 (RPhys n) := by
  refine ⟨Rigid.rightFlip_inv.injective, by norm_num, ?_, ?_⟩
  · intro i j h
    rw [RPhys_apply,if_neg h]
  · intro i
    rw [RPhys_apply,if_pos rfl,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (bPhys n - xPhys i)]⟩)

theorem acc_bound {x : Fin d → ℝ} (hx : ∑ i, x i ^ 2 = 1) (k : ℕ) :
    |Partial.acc (vecMulVec x x) k| ≤ 1 := by
  unfold Partial.acc
  rw [← hx]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [vecMulVec_apply, ← sq]
  split <;> simp [sq_nonneg]

theorem sparse_rootT {x : Site n → ℝ} (hx : ∑ i, x i ^ 2 = 1) :
    Sparse leftFlip (2 * Real.sqrt (bPhys n))
      (bPhys n • rootT (DPhys n) (TPhys n) (vecMulVec x x)) := by
  refine ⟨Rigid.leftFlip_inv.injective,by positivity,?_,?_⟩
  · intro i j h
    simp [rootT,TPhys_apply,h]
  · intro i
    simp only [Matrix.smul_apply,smul_eq_mul,rootT,of_apply,DPhys,diagonal_apply_eq,
      TPhys_apply]
    apply root_bound (grid_le i) (grid_left i)
    rw [Partial.eq_p,diagonal_apply_eq,Partial.p]
    split <;> first | exact acc_bound hx _ | rw [abs_neg]; exact acc_bound hx _

theorem sparse_rootR {x : Site n → ℝ} (hx : ∑ i, x i ^ 2 = 1) :
    Sparse rightFlip (2 * Real.sqrt (bPhys n))
      (bPhys n • rootR (bPhys n) (DPhys n) (RPhys n) (vecMulVec x x)) := by
  refine ⟨Rigid.rightFlip_inv.injective,by positivity,?_,?_⟩
  · intro i j h
    simp [rootR,RPhys_apply,h]
  · intro i
    simp only [Matrix.smul_apply,smul_eq_mul,rootR,of_apply,DPhys,diagonal_apply_eq,
      RPhys_apply]
    apply root_bound (Nat.sub_le _ (gridSlot i)) (grid_right i)
    rw [Partial.eq_q,diagonal_apply_eq,Partial.q]
    split <;> first | exact acc_bound hx _ | rw [abs_neg]; exact acc_bound hx _

end SynchronousBinary.Tsirelson.Band.Distances
