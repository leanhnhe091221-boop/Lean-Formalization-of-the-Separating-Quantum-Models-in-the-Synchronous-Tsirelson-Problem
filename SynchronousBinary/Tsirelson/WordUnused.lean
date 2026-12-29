import SynchronousBinary.Tsirelson.Word
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Unused positive gaps at specialization, Appendix A.3.
The hypothesis on linear relations and the lower bound on the reduced
denominator are separated from the combinatorial conclusion. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Consequence of specializing the linear independence over the gap field. -/
def EqualMultiplicities (y : κ → ℝ) : Prop :=
  ∀ (n : κ → ℕ) (q : ℚ), (∑ j, (n j : ℝ) * y j) = q → ∀ i j, n i = n j

/-- At a rational sum, the reduced denominator of F(p) exceeds every
reciprocal unused gap, in the scale where the threshold is one. -/
def DenominatorTest (P : ℕ) (y : κ → ℝ) : Prop :=
  (¬ ∃ q : ℚ, (∑ j, y j) = q) ∨
    ∃ A D : ℕ, Nat.Coprime D A ∧
      (D : ℝ) * ((∑ j, y j) * P) = A ∧ ∀ j, 1 < (D : ℝ) * y j

variable [DecidableEq ι] (p : ι → ℕ) (y : κ → ℝ)

theorem no_unused (hp : ∀ i, 0 < p i) (hy : ∀ j, 0 < y j)
    (hr : EqualMultiplicities y) (hd : DenominatorTest (∏ i, p i) y)
    (m : ι → ℕ) (n : κ → ℕ)
    (h : (∑ i, (m i : ℝ) / p i) + (∑ j, (n j : ℝ) * y j) = 1) :
    ∀ j, n j = 0 := by
  intro j
  by_contra hn
  have hn' : 0 < (n j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let q : ℚ := 1 - ∑ i, (m i : ℚ) / p i
  have he : (∑ l, (n l : ℝ) * y l) = q := by
    dsimp [q]
    push_cast
    linarith
  have hc := hr n q he
  have hsum : (∑ l, (n l : ℝ) * y l) = n j * ∑ l, y l := by
    rw [mul_sum]
    exact sum_congr rfl (fun l _ => by rw [hc l j])
  rcases hd with hirr | ⟨A, D, hcop, hDA, hD⟩
  · apply hirr
    refine ⟨q / n j, ?_⟩
    rw [Rat.cast_div, Rat.cast_natCast, eq_div_iff hn'.ne', mul_comm, ← hsum, he]
  let P := ∏ i, p i
  let a := ∑ i, m i * other p i
  have hc' : (a : ℝ) + n j * ((∑ l, y l) * P) = P := by
    rw [hsum] at h
    rw [← mul_assoc]
    change ((∑ i, m i * other p i : ℕ) : ℝ) + _ = _
    rw [← clear_denominators p m hp, ← add_mul, h, one_mul]
  have hi : D * a + n j * A = D * P := by
    have heq : (D : ℝ) * a + n j * (A : ℝ) = D * (P : ℝ) := by
      rw [← hDA]
      change (D : ℝ) * a + n j * ((D : ℝ) * ((∑ l, y l) * P)) = _
      linear_combination D * hc'
    exact_mod_cast heq
  have hdiv : D ∣ n j := by
    apply hcop.dvd_of_dvd_mul_right
    apply (Nat.dvd_add_right (Nat.dvd_mul_right D a)).mp
    rw [hi]
    exact Nat.dvd_mul_right _ _
  have hbound : (D : ℝ) ≤ n j := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv
  have hl : (n j : ℝ) * y j ≤ ∑ l, (n l : ℝ) * y l :=
    single_le_sum (f := fun l => (n l : ℝ) * y l)
      (fun l _ => mul_nonneg (Nat.cast_nonneg _) (hy l).le) (mem_univ j)
  have hpos : 0 ≤ ∑ i, (m i : ℝ) / p i :=
    sum_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith [hD j, mul_le_mul_of_nonneg_right hbound (hy j).le]

omit [DecidableEq ι] in
/-- Last step of the Bézout estimate. A fixed integral combination of the
numerator and denominator bounds their gcd. -/
theorem bezout_bound (A B K : ℕ) (u v : ℤ)
    (hK : 0 < K) (h : u * (A : ℤ) + v * B = K) :
    Nat.gcd A B ≤ K := by
  have ha : ((Nat.gcd A B : ℕ) : ℤ) ∣ A := by exact_mod_cast Nat.gcd_dvd_left A B
  have hb : ((Nat.gcd A B : ℕ) : ℤ) ∣ B := by exact_mod_cast Nat.gcd_dvd_right A B
  have hd : ((Nat.gcd A B : ℕ) : ℤ) ∣ K := by
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)
  exact Nat.le_of_dvd hK (by exact_mod_cast hd)

/-- Pure powers over the selected letters, even when unused letters may
occur in shorter words. The actual threshold is H. -/
theorem pure_with_unused [DecidableEq κ]
    (hp : ∀ i, 0 < p i) (hc : Pairwise fun i j => (p i).Coprime (p j))
    (hy : ∀ j, 0 < y j) (hr : EqualMultiplicities y)
    (hd : DenominatorTest (∏ i, p i) y) {H : ℝ} (hH : 0 < H) (w : List (ι ⊕ κ)) :
    cost (Sum.elim (fun i => H / p i) (fun j => H * y j)) w = H ↔
      ∃ i, w = List.replicate (p i) (.inl i) := by
  constructor
  · intro hw
    let : BEq (ι ⊕ κ) := instBEqOfDecidableEq
    let m (i : ι) := w.count (.inl i)
    let n (j : κ) := w.count (.inr j)
    rw [cost_counts, Fintype.sum_sum_type] at hw
    simp only [Sum.elim_inl, Sum.elim_inr] at hw
    have he : (∑ i, (m i : ℝ) / p i) + (∑ j, (n j : ℝ) * y j) = 1 := by
      apply mul_left_cancel₀ hH.ne'
      rw [mul_add, mul_sum, mul_sum, mul_one]
      refine Eq.trans ?_ hw
      congr 1
      · exact sum_congr rfl fun i _ => by dsimp [m]; ring
      · exact sum_congr rfl fun j _ => by dsimp [n]; ring
    have hn := no_unused p y hp hy hr hd m n he
    simp only [hn, Nat.cast_zero, zero_mul, sum_const_zero, add_zero] at he
    obtain ⟨i, hi, hz⟩ := pure_counts p m hp hc he
    have hlen : w.count (.inl i) = w.length := by
      apply List.count_eq_length.mpr
      rintro (j | j) hj
      · by_cases hij : j = i
        · rw [hij]
        exact False.elim (List.not_mem_of_count_eq_zero (hz j hij) hj)
      · exact False.elim (List.not_mem_of_count_eq_zero (hn j) hj)
    exact ⟨i, by rw [← hi]; exact (List.replicate_count_eq_of_count_eq_length hlen).symm⟩
  · rintro ⟨i, rfl⟩
    have hi : (p i : ℝ) ≠ 0 := by exact_mod_cast (hp i).ne'
    rw [cost_replicate, Sum.elim_inl]
    field_simp

end SynchronousBinary.Tsirelson.Word
