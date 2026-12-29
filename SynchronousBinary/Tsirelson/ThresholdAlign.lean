import SynchronousBinary.Tsirelson.ThresholdFive
import SynchronousBinary.FactorProjectionEquivalence

/-! Equal-trace nested families are simultaneously unitarily conjugate in a finite factor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
namespace SynchronousBinary.Tsirelson.Threshold
open Weighted Restricted VonNeumannFactor
open scoped ComplexOrder

namespace Factor
variable (Z : Space.{0}) (hf : IsFactor Z.M) (hz : ∀ a, Z.tr (star a*a) = 0 → a = 0)
variable {I : Type} [Fintype I] (P Q : I → Z.Alg)

include hf hz in
theorem align (hp : ∀ i, IsStarProjection (P i)) (hq : ∀ i, IsStarProjection (Q i))
    (op : ∀ i j, i ≠ j → P i * P j = 0) (oq : ∀ i j, i ≠ j → Q i * Q j = 0)
    (sp : ∑ i, P i = 1) (sq : ∑ i, Q i = 1) (ht : ∀ i, Z.tr (P i) = Z.tr (Q i)) :
    ∃ U : unitary Z.Alg, ∀ i, Unitary.conjStarAlgAut ℂ _ U (Q i) = P i := by
  classical
  choose V h₁ h₂ h₃ using fun i =>
    equal_trace_projection_equivalence Z.M hf Z.tr Z.cyc hz _ _ (hp i) (hq i) (ht i)
  have l (i) : P i * V i = V i := by rw [← h₂, mul_assoc, h₃]
  have r (i) : V i * Q i = V i := by rw [← h₁, h₃]
  have h (i j) (hij : i ≠ j) : star (V i) * V j = 0 := by
    rw [← l i, star_mul, (hp i).isSelfAdjoint.star_eq, ← l j, mul_assoc, ← mul_assoc (P i),
      op _ _ hij, zero_mul, mul_zero]
  have h' (i j) (hij : i ≠ j) : V i * star (V j) = 0 := by
    rw [← r j, star_mul, (hq j).isSelfAdjoint.star_eq, ← r i, mul_assoc, ← mul_assoc (Q i),
      oq _ _ hij, zero_mul, mul_zero]
  have hU : (∑ i, V i) ∈ unitary Z.Alg := by
    constructor
    · rw [star_sum, Finset.sum_mul, ← sq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · exact h₁ _
      · exact fun j _ hji => h i j hji.symm
      · simp
    · rw [star_sum, Finset.sum_mul, ← sp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · exact h₂ _
      · exact fun j _ hji => h' i j hji.symm
      · simp
  refine ⟨⟨_, hU⟩, fun i => ?_⟩
  change (∑ j, V j) * Q i * star (∑ j, V j) = P i
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · rw [r, star_sum, Finset.mul_sum, Finset.sum_eq_single i]
    · exact h₂ _
    · exact fun j _ hji => h' _ _ hji.symm
    · simp
  · intro j _ hji
    rw [← r j, mul_assoc, oq _ _ hji, mul_zero]
  · simp

variable {n : ℕ}
def level (P : Fin n → Z.Alg) : ℕ → Z.Alg
  | 0 => 1
  | k+1 => if h : k < n then P ⟨k,h⟩ else 0

lemma layer (s : Stair Z.Alg) (i : Fin (s.n+1)) :
    s.toAtoms.R i = level Z s.P i.val - level Z s.P (i.val+1) := by
  cases i with
  | mk i hi => cases i <;> rfl

include hf hz in
theorem align_stair (a : ℝ) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (A B : Fin n → Z.Alg) (hA : ∀ i, IsStarProjection (A i)) (hB : ∀ i, IsStarProjection (B i))
    (nA : ∀ i j, i ≤ j → A i * A j = A j) (nB : ∀ i j, i ≤ j → B i * B j = B j)
    (htr : ∀ i, Z.tr (A i) = Z.tr (B i)) :
    ∃ U : unitary Z.Alg, Unitary.conjStarAlgAut ℂ _ U (stairSum a w B) = stairSum a w A := by
  let s : Stair Z.Alg := ⟨n, a, w, hw, A, hA, nA⟩
  let t : Stair Z.Alg := ⟨n, a, w, hw, B, hB, nB⟩
  have hl (k : ℕ) : Z.tr (level Z A k) = Z.tr (level Z B k) := by
    cases k with
    | zero => rfl
    | succ k =>
      rw [level, level]
      split
      · exact htr _
      · rfl
  have he (i : Fin (n+1)) : Z.tr (s.toAtoms.R i) = Z.tr (t.toAtoms.R i) := by
    rw [layer, layer, map_sub, map_sub]
    exact congrArg₂ (· - ·) (hl _) (hl _)
  obtain ⟨U,hu⟩ := align Z hf hz _ _ s.toAtoms.proj t.toAtoms.proj
    s.toAtoms.orth t.toAtoms.orth s.toAtoms.total t.toAtoms.total he
  refine ⟨U, ?_⟩
  change Unitary.conjStarAlgAut ℂ _ U t.X = s.X
  rw [← s.toAtoms_eval, ← t.toAtoms_eval]
  simp only [Atoms.eval, map_sum, map_smul, hu]
  rfl

end Factor
end SynchronousBinary.Tsirelson.Threshold
