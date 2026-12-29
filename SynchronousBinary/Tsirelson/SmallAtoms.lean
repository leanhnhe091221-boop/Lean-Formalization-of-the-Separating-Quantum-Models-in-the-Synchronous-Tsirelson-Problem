import SynchronousBinary.Tsirelson.WeightedAtoms
import SynchronousBinary.Tsirelson.SmallSpectral

/-! Orthogonal spectral atoms of a staircase. Equal or empty bins are allowed.
The projection at a bin is the difference of two consecutive nested cuts. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Stair
variable {A : Type*} [Ring A] [StarRing A] (s : Stair A)

private def level : ℕ → A
  | 0 => 1
  | k+1 => if h : k < s.n then s.P ⟨k,h⟩ else 0

private theorem level_proj (k : ℕ) : IsStarProjection (s.level k) := by
  cases k with
  | zero => exact IsStarProjection.one _
  | succ k =>
    rw [level]
    split
    · exact s.proj _
    · exact IsStarProjection.zero _

private theorem level_nested {k l : ℕ} (h : k ≤ l) : s.level k * s.level l = s.level l := by
  cases k with
  | zero => simp [level]
  | succ k =>
    cases l with
    | zero => omega
    | succ l =>
      simp only [level]
      by_cases hl : l < s.n
      · rw [dif_pos hl, dif_pos (by omega : k < s.n)]
        exact s.nested _ _ (Fin.le_def.mpr (by simp; omega))
      · simp [hl]

private theorem level_mul (k l : ℕ) : s.level k * s.level l = s.level (max k l) := by
  rcases le_total k l with h|h
  · rw [max_eq_right h, s.level_nested h]
  · have hs := congrArg star (s.level_nested h)
    rw [star_mul, (s.level_proj k).isSelfAdjoint.star_eq,
      (s.level_proj l).isSelfAdjoint.star_eq] at hs
    rw [max_eq_left h, hs]

private def layer (k : ℕ) := s.level k - s.level (k+1)

private theorem layer_proj (k : ℕ) : IsStarProjection (s.layer k) :=
  (s.level_proj (k+1)).sub_of_mul_eq_left (s.level_proj k)
    (by rw [s.level_mul, max_eq_left (by omega : k ≤ k+1)])

private theorem level_layer (i j : ℕ) :
    s.level i * s.layer j = if i ≤ j then s.layer j else 0 := by
  rw [layer, mul_sub, level_mul, level_mul]
  by_cases h : i ≤ j
  · rw [if_pos h, max_eq_right h, max_eq_right (by omega : i ≤ j+1)]
  · rw [if_neg h, max_eq_left (by omega : j ≤ i), max_eq_left (by omega : j+1 ≤ i), sub_self]

private theorem layer_orth (i j : ℕ) (h : i ≠ j) : s.layer i * s.layer j = 0 := by
  rw [show s.layer i = s.level i - s.level (i+1) from rfl, sub_mul,
    s.level_layer, s.level_layer]
  split_ifs <;> first | exact sub_self _ | omega

private theorem layer_sum : ∑ i : Fin (s.n+1), s.layer i.val = 1 := by
  rw [Fin.sum_univ_eq_sum_range s.layer]
  unfold layer
  rw [Finset.sum_range_sub' s.level]
  simp [level]

/-- The locations are the partial sums of all preceding jumps. -/
def toAtoms : Atoms A where
  n := s.n
  loc j := s.base + ∑ i : Fin s.n, if i.val < j.val then s.jump i else 0
  mono := by
    intro i j h
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro k _
    split_ifs <;> first | exact le_rfl | exact s.nonneg k | omega
  R i := s.layer i.val
  proj i := s.layer_proj _
  orth i j h := s.layer_orth _ _ (fun e => h (Fin.ext e))
  total := s.layer_sum

variable [Algebra ℂ A]

theorem toAtoms_eval : s.toAtoms.eval = s.X := by
  have h (i : Fin s.n) (j : Fin (s.n+1)) :
      s.P i * s.layer j = if i.val < j.val then s.layer j else 0 := by
    have e : s.level (i.val+1) = s.P i := by simp [level, i.isLt]
    rw [← e, s.level_layer]
    rfl
  calc
    _ = ∑ j : Fin (s.n+1), s.X * s.layer j := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [toAtoms, X, stairSum, add_mul, smul_mul_assoc, one_mul, Finset.sum_mul,
        Complex.ofReal_add, Complex.ofReal_sum, add_smul, Finset.sum_smul, h]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    _ = _ := by rw [← Finset.mul_sum, layer_sum, mul_one]

end Stair

/-- Norm convergence of finite orthogonal spectral sums in the original
algebra. No extension of the tracial probability space is needed. -/
theorem atoms_approximation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : VonNeumannAlgebra H) {x : N.toStarSubalgebra}
    (hx : IsSelfAdjoint x) :
    ∃ s : ℕ → Atoms N.toStarSubalgebra, (∀ n, IsSelfAdjoint (s n).eval) ∧
      Tendsto (fun n => (s n).eval) atTop (𝓝 x) := by
  obtain ⟨t, ht, _⟩ := stair_approximation N hx
  refine ⟨fun n => (t n).toAtoms, ?_, ?_⟩
  · intro n
    rw [Stair.toAtoms_eval]
    exact (t n).X_sa
  · simpa only [Stair.toAtoms_eval] using ht

end SynchronousBinary.Tsirelson.Weighted
