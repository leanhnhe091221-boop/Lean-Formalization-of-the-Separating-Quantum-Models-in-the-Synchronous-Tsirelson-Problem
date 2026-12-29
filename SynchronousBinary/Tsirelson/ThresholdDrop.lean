import SynchronousBinary.Tsirelson.ThresholdCosts
import SynchronousBinary.MatrixModel

/-! Drop the filler coordinates after releasing the scalar-sum constraint. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open Word Finset
open scoped ComplexOrder

namespace Positions
variable (n d : ℕ) (C : Fin 5 → Fin 5 → ℝ) (t : Fin 5 → ℝ)
    (b : Fin 4 → ℝ) (ℓ : ℝ)

abbrev K := Fin 4 ⊕ Fin n
def keep : K n → J n d := Sum.elim (base n d) (test n d)
def restrict (Y : Moments (J n d)) : Moments (K n) := fun i j => Y (keep n d i) (keep n d j)

theorem restrict_approx {Y : Moments (J n d)} (hY : MatrixApproximable Y) :
    MatrixApproximable (restrict n d Y) := by
  intro ε he
  obtain ⟨M, ⟨r, hr, P, hp, rfl⟩, hu⟩ := hY ε he
  exact ⟨_, ⟨r, hr, P ∘ keep n d, fun i => hp _, rfl⟩, fun i j => hu _ _⟩

def edge (u v : J n d) : ℝ :=
  if u.2.val = v.2.val then if u.1 < v.1 then C u.1 v.1 else 0
  else if v.2.val < u.2.val then t u.1 else 0

def row (Y : Moments (J n d)) (u : J n d) : ℝ :=
  f n d C t b ℓ u * Y u u + ∑ v, edge n d C t u v * Y u v

def core (M : Moments (K n)) : ℝ :=
  (∑ i : Fin 4, (b i * M (.inl i) (.inl i) + ∑ j : Fin 4,
    (if i < j then C i.castSucc j.castSucc else 0) * M (.inl i) (.inl j))) +
  ∑ k : Fin n, (charge t b ℓ (k.val+1) * M (.inr k) (.inr k) +
    ((∑ i : Fin 4, t 0 * M (.inr k) (.inl i)) +
     ∑ j : Fin n, (if j < k then t 0 else 0) * M (.inr k) (.inr j)))

def sides (Y : Moments (J n d)) (j : Fin (n+d+1)) : ℝ :=
  (∑ i : Fin 4, edge n d C t (base n d i) (aux n d j) * Y (base n d i) (aux n d j)) +
    ∑ k : Fin n, edge n d C t (test n d k) (aux n d j) * Y (test n d k) (aux n d j)

def extras (Y : Moments (J n d)) (j : Fin (n+d+1)) : ℝ :=
  fee n d C t j.val * Y (aux n d j) (aux n d j) + sides n d C t Y j

theorem edgeBB (i j : Fin 4) :
    edge n d C t (base n d i) (base n d j) =
    if i < j then C i.castSucc j.castSucc else 0 := by simp [edge, base]

theorem edgeBT (i : Fin 4) (k : Fin n) :
    edge n d C t (base n d i) (test n d k) = 0 := by simp [edge, base, test]

theorem edgeTB (k : Fin n) (i : Fin 4) :
    edge n d C t (test n d k) (base n d i) = t 0 := by simp [edge, base, test]

theorem edgeTT (k j : Fin n) :
    edge n d C t (test n d k) (test n d j) = if j < k then t 0 else 0 := by
  by_cases h : k = j
  · subst j; simp [edge, test]
  · simp [edge, test, show k.val ≠ j.val from fun e => h (Fin.ext e)]

theorem edgeAux (ht : t 4 = 0) (j : Fin (n+d+1)) (u : J n d) :
    edge n d C t (aux n d j) u = 0 := by
  have h : ¬(4:Fin 5) < u.1 := by omega
  simp [edge, aux, h, ht]

variable (Y : Moments (J n d)) (hz : ∀ k u, Y (skip n d k) u = 0 ∧ Y u (skip n d k) = 0)
include hz in
theorem row_drop (u : J n d) :
    row n d C t b ℓ Y u = f n d C t b ℓ u * Y u u +
      ((∑ i, edge n d C t u (base n d i) * Y u (base n d i)) +
       (∑ k, edge n d C t u (test n d k) * Y u (test n d k)) +
        ∑ j, edge n d C t u (aux n d j) * Y u (aux n d j)) := by
  rw [row, sum_split]
  simp only [fun k => (hz k u).2, mul_zero, sum_const_zero, add_zero]

include hz in
theorem split_score (ht : t 4 = 0) :
    posScore (lengths n d) C t (f n d C t b ℓ) Y =
      core n C t b ℓ (restrict n d Y) + ∑ j, extras n d C t Y j := by
  change ∑ u, row n d C t b ℓ Y u = _
  rw [sum_split]
  have hs (k : Fin n) : row n d C t b ℓ Y (skip n d k) = 0 := by
    simp only [row, fun u => (hz k u).1, mul_zero, sum_const_zero, add_zero]
  have hg (j : Fin (n+d+1)) : row n d C t b ℓ Y (aux n d j) =
      fee n d C t j.val * Y (aux n d j) (aux n d j) := by
    simp only [row, edgeAux n d C t ht, zero_mul, sum_const_zero, add_zero, f_aux]
  simp only [hs, hg, sum_const_zero, add_zero]
  simp only [row_drop n d C t b ℓ Y hz, f_base, f_test, edgeBB, edgeBT, edgeTB, edgeTT,
    zero_mul, sum_const_zero, add_zero, core, restrict, keep, Sum.elim_inl, Sum.elim_inr,
    extras, sides, sum_add_distrib]
  rw [sum_comm (f := fun i j => edge n d C t (base n d i) (aux n d j) *
    Y (base n d i) (aux n d j)), sum_comm (f := fun i j =>
    edge n d C t (test n d i) (aux n d j) * Y (test n d i) (aux n d j))]
  abel

theorem sides_tail (j : Fin (n+d+1)) (hj : n < j.val) : sides n d C t Y j = 0 := by
  have h₁ : 0 < j.val := by omega
  have h₂ (k : Fin n) : k.val + 1 < j.val := by omega
  simp [sides, edge, base, test, aux, h₁.ne, fun k => (h₂ k).ne,
    fun k => not_lt.mpr (h₂ k).le]

theorem sides_front (hy : Admissible Y) (j : Fin (n+d+1)) :
    - (incident n C t * Y (aux n d j) (aux n d j)) ≤ sides n d C t Y j := by
  have h (u : J n d) (r : ℝ) (hr : |edge n d C t u (aux n d j)| ≤ r) :
      - (r * Y (aux n d j) (aux n d j)) ≤ edge n d C t u (aux n d j) * Y u (aux n d j) := by
    apply neg_le.mp
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_of_nonneg (hy.2.1 _ _)]
    exact mul_le_mul hr ((hy.1 _ _).le.trans (hy.2.2.1 _ _)) (hy.2.1 _ _)
      ((abs_nonneg _).trans hr)
  unfold incident sides
  rw [add_mul, neg_add, sum_mul, sum_mul, ← sum_neg_distrib, ← sum_neg_distrib]
  refine add_le_add (sum_le_sum fun i _ => h _ _ ?_) (sum_le_sum fun k _ => h _ _ ?_)
  · have hi : i.castSucc < (4:Fin 5) := i.isLt
    simp [edge, base, aux, hi]
    split <;> simp
  · simp [edge, test, aux]
    split_ifs <;> simp
    positivity

theorem drop_score (hd : 0 < d) (ht : t 4 = 0) (hy : Admissible Y)
    (hz : ∀ k : Fin (lengths n d 1+1), 0 < k.val → Y ⟨1, k⟩ ⟨1, k⟩ = 0) :
    core n C t b ℓ (restrict n d Y) ≤ posScore (lengths n d) C t (f n d C t b ℓ) Y := by
  have hs (k : Fin n) (u : J n d) : Y (skip n d k) u = 0 ∧ Y u (skip n d k) = 0 := by
    have h : Y (skip n d k) u = 0 :=
      le_antisymm ((hy.2.2.1 _ _).trans_eq (hz k.succ (Nat.succ_pos _))) (hy.2.1 _ _)
    exact ⟨h, (hy.1 _ _).trans h⟩
  rw [split_score n d C t b ℓ Y hs ht]
  apply le_add_of_nonneg_right
  refine sum_nonneg fun j _ => ?_
  unfold extras
  rcases le_or_gt j.val n with hj | hj
  · exact neg_le_iff_add_nonneg'.mp ((neg_le_neg
      (mul_le_mul_of_nonneg_right (fee_front n d C t hd _ hj) (hy.2.1 _ _))).trans
        (sides_front n d C t Y hy j))
  · rw [sides_tail _ _ _ _ Y _ hj, add_zero, fee_tail _ _ _ _ _ hj.le]
    refine mul_nonneg (mul_nonneg (sub_nonneg.mpr ?_)
      (div_nonneg (budget_pos _ _ _).le (by positivity))) (hy.2.1 _ _)
    exact_mod_cast (show j.val ≤ n+d by omega)

end Positions
end SynchronousBinary.Tsirelson.Threshold
