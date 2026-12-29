import SynchronousBinary.Tsirelson.ThresholdDrop
import SynchronousBinary.Tsirelson.ThresholdScalarize

/-! Adding the half-trace projections at the end of the filler chain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open Word Finset
open scoped ComplexOrder

namespace Positions
variable (n d : ℕ)
variable {A : Type} [Ring A] (P : K n → A) (Q : Fin (n+d+1) → A)

def assembleFn : ∀ i, Fin (lengths n d i + 1) → A
    | 0 => Fin.cons (P (.inl 0)) (fun k => P (.inr k))
    | 1 => Fin.cons (P (.inl 1)) (fun _ => 0)
    | 2 => fun _ => P (.inl 2)
    | 3 => fun _ => P (.inl 3)
    | 4 => Q

def assemble (v : J n d) : A := assembleFn n d P Q v.1 v.2

@[simp] lemma assemble_base (i : Fin 4) :
    assemble n d P Q (base n d i) = P (.inl i) := by fin_cases i <;> rfl

@[simp] lemma assemble_test (k : Fin n) :
    assemble n d P Q (test n d k) = P (.inr k) := rfl

@[simp] lemma assemble_skip (k : Fin n) :
    assemble n d P Q (skip n d k) = 0 := rfl

@[simp] lemma assemble_aux (j : Fin (n+d+1)) :
    assemble n d P Q (aux n d j) = Q j := rfl

@[simp] lemma assemble_keep (i : K n) :
    assemble n d P Q (keep n d i) = P i := by cases i <;> simp [keep]

lemma casesPos (p : J n d → Prop) (h₀ : ∀ i, p (base n d i))
    (h₁ : ∀ k, p (test n d k)) (h₂ : ∀ k, p (skip n d k))
    (h₃ : ∀ j, p (aux n d j)) (v : J n d) : p v := by
  obtain ⟨i, j⟩ := v
  fin_cases i
  · change Fin (n+1) at j
    cases j using Fin.cases with
    | zero => exact h₀ 0
    | succ k => exact h₁ k
  · change Fin (n+1) at j
    cases j using Fin.cases with
    | zero => exact h₀ 1
    | succ k => exact h₂ k
  · change Fin 1 at j
    fin_cases j
    exact h₀ 2
  · change Fin 1 at j
    fin_cases j
    exact h₀ 3
  · exact h₃ j

lemma assemble_proj [StarRing A] (hp : ∀ i, IsStarProjection (P i)) (hq : ∀ j, IsStarProjection (Q j))
    (v : J n d) : IsStarProjection (assemble n d P Q v) := by
  refine casesPos n d (fun u => IsStarProjection (assemble n d P Q u)) ?_ ?_ ?_ ?_ v
  · intro i; rw [assemble_base]; exact hp _
  · intro k; rw [assemble_test]; exact hp _
  · intro k; rw [assemble_skip]; exact ⟨zero_mul _, star_zero _⟩
  · intro j; rw [assemble_aux]; exact hq _

lemma assemble_sum :
    ∑ v, assemble n d P Q v = (∑ i, P i) + ∑ j, Q j := by
  rw [sum_split, Fintype.sum_sum_type]
  simp only [assemble_base, assemble_test, assemble_skip, assemble_aux, sum_const_zero, add_zero]

variable {F : Type} [Fintype F] (hd : Fintype.card F ≤ d)

def lastIndex (i : F) : Fin (n+d+1) :=
  ⟨n+d+1 - Fintype.card F + (Fintype.equivFin F i).val,
    by have := (Fintype.equivFin F i).isLt; omega⟩

lemma lastIndex_inj : Function.Injective (lastIndex n d hd) := by
  intro i j h
  apply (Fintype.equivFin F).injective
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val h)

variable (R : F → A)
def pad : Fin (n+d+1) → A := Function.extend (lastIndex n d hd) R (fun _ => 0)

lemma pad_on (i : F) : pad n d hd R (lastIndex n d hd i) = R i :=
  (lastIndex_inj n d hd).extend_apply _ _ _

lemma pad_off (j : Fin (n+d+1)) (hj : ¬∃ i, lastIndex n d hd i = j) :
    pad n d hd R j = 0 := Function.extend_apply' _ _ _ hj

lemma pad_proj [StarRing A] (hp : ∀ i, IsStarProjection (R i)) (j : Fin (n+d+1)) :
    IsStarProjection (pad n d hd R j) := by
  by_cases h : ∃ i, lastIndex n d hd i = j
  · obtain ⟨i, rfl⟩ := h
    rw [pad_on]; exact hp _
  · rw [pad_off _ _ _ _ _ h]
    exact ⟨zero_mul _, star_zero _⟩

lemma last_sum {G : Type} [AddCommMonoid G] (g : Fin (n+d+1) → G)
    (hz : ∀ j, (¬∃ i, lastIndex n d hd i = j) → g j = 0) :
    ∑ j, g j = ∑ i, g (lastIndex n d hd i) := by
  rw [← sum_image (lastIndex_inj n d hd).injOn]
  symm
  apply sum_subset (subset_univ _)
  intro j _ hj
  exact hz _ (fun ⟨i, hi⟩ => hj (mem_image.mpr ⟨i, mem_univ _, hi⟩))

lemma pad_sum : ∑ j, pad n d hd R j = ∑ i, R i := by
  rw [last_sum n d hd _ (pad_off _ _ _ _)]
  simp only [pad_on]

def residual (C : Fin 5 → Fin 5 → ℝ) (t : Fin 5 → ℝ) (m : ℕ) :=
  (m:ℝ) * ((m:ℝ) * (budget n C t / d))

theorem extras_bound (C : Fin 5 → Fin 5 → ℝ) (t : Fin 5 → ℝ) (Y : Moments (J n d))
    (hz : ∀ j, (¬∃ i, lastIndex n d hd i = j) →
      ∀ v, Y v (aux n d j) = 0)
    (ht : ∀ i, Y (aux n d (lastIndex n d hd i)) (aux n d (lastIndex n d hd i)) = 1/2) :
    ∑ j, extras n d C t Y j ≤ residual n d C t (Fintype.card F) := by
  rw [last_sum n d hd]
  · have hb : 0 ≤ budget n C t / d := div_nonneg (budget_pos _ _ _).le (by positivity)
    have h (i : F) : extras n d C t Y (lastIndex n d hd i) ≤
        (Fintype.card F:ℝ) * (budget n C t / d) := by
      have hj : n < (lastIndex n d hd i).val := by unfold lastIndex; dsimp; omega
      have hu : n + d ≤ Fintype.card F + (lastIndex n d hd i).val := by
        unfold lastIndex; dsimp; omega
      have hl : ((n:ℝ)+d) - (lastIndex n d hd i).val ≤ Fintype.card F := by
        apply sub_le_iff_le_add.mpr
        exact_mod_cast hu
      rw [extras, sides_tail _ _ _ _ _ _ hj, add_zero, fee_tail _ _ _ _ _ hj.le, ht]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hb)
        (by norm_num : (0:ℝ) ≤ 1/2)).trans
          (mul_le_of_le_one_right (mul_nonneg (by positivity) hb) (by norm_num))
    simpa [residual] using sum_le_sum (s := univ) (fun i _ => h i)
  · intro j hj
    simp only [extras, sides, hz j hj, mul_zero, sum_const_zero, add_zero]

end Positions
end SynchronousBinary.Tsirelson.Threshold
