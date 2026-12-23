import SynchronousBinary.Shared.Analysis.SolutionGroupProjectionFamily
import SynchronousBinary.Shared.Projections.ProjectionRelationTransfer
import SynchronousBinary.Shared.Traces.NormalTracialMomentModels

/-! Pair moments preserve the row partitions, variable marginals and parity
constraints in a faithful tracial target algebra. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.SolutionProjection
open Quantum ProjectionRelationTransfer
open scoped ComplexOrder

variable {R C B : Type*} (S : SparseSystem R C)
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (σ : B →ₚ[ℂ] ℂ) (hσ : σ 1 = 1)
  (htr : ∀ x y : B, σ (x * y) = σ (y * x))
  (hfaith : ∀ x : B, σ (star x * x) = 0 → x = 0)
  (Q : Index R C → B) (hQ : ∀ i, IsStarProjection (Q i))
  (hm : ∀ i j, (σ (Q i * Q j)).re =
    (inner ℂ (state S) ((leftFamily S i * leftFamily S j) (state S))).re)

include hσ hfaith hQ hm in
theorem transferred_row_sum (hJ : SolutionGroup.J S ≠ 1) (r : R) :
    (∑ a : Outcome, Q (.inr (r, a))) = 1 := by
  let τ := CommutingStrategy.vectorState (state S)
  have hτ : τ 1 = 1 := CommutingStrategy.vectorState_one _ (GroupHilbert.centralState_norm _ hJ)
  have h := affine_relation_transfer τ σ hτ hσ hfaith
    (fun a : Outcome => leftFamily S (.inr (r, a))) (fun a => Q (.inr (r, a)))
    (fun a => left_projection S _) (fun a => hQ _) (fun a b => hm _ _)
    (-1) (fun _ => 1) (by simp [leftFamily, (leftRow S r).complete])
  apply sub_eq_zero.mp
  simpa only [neg_one_smul, one_smul, sub_eq_add_neg, add_comm] using h

include htr hfaith hQ hm in
theorem transferred_row_orthogonal (r : R) (a b : Outcome) (hab : a ≠ b) :
    Q (.inr (r, a)) * Q (.inr (r, b)) = 0 := by
  apply projection_mul_zero_of_real_trace_zero σ htr hfaith _ _ (hQ _) (hQ _)
  rw [hm]
  change (inner ℂ (state S) (((leftRow S r).proj a * (leftRow S r).proj b) (state S))).re = 0
  rw [(leftRow S r).orthogonal a b hab]
  simp

include htr hfaith hQ hm in
theorem transferred_wrong_parity_zero (r : R) (a : Outcome) (ha : (∑ i, a i) ≠ S.rhs r) :
    Q (.inr (r, a)) = 0 := by
  have hz : Q (.inr (r, a)) * Q (.inr (r, a)) = 0 := by
    apply projection_mul_zero_of_real_trace_zero σ htr hfaith _ _ (hQ _) (hQ _)
    rw [hm]
    change (inner ℂ (state S) (leftFamily S (.inr (r, a))
      (leftFamily S (.inr (r, a)) (state S)))).re = 0
    rw [wrong_parity_vector_zero S r a ha, map_zero, inner_zero_right, Complex.zero_re]
  rwa [(hQ (.inr (r, a))).isIdempotentElem.eq] at hz

include hfaith hQ hm in
theorem transferred_row_marginal (r : R) (i : Fin 3) :
    Q (.inl (S.column r i)) = ∑ a : Outcome, if a i = 1 then Q (.inr (r, a)) else 0 := by
  let f : Option Outcome → Index R C := fun j =>
    j.elim (.inl (S.column r i)) (fun a => .inr (r, a))
  let c : Option Outcome → ℝ := fun j => j.elim (-1) (fun a => if a i = 1 then 1 else 0)
  have h := linear_relation_transfer (CommutingStrategy.vectorState (state S)) σ hfaith
    (fun j => leftFamily S (f j)) (fun j => Q (f j))
    (fun j => (left_projection S _).isSelfAdjoint) (fun j => (hQ _).isSelfAdjoint)
    (fun j k => hm _ _) c (by
      simp only [c, f, Fintype.sum_option, Option.elim_none, Option.elim_some,
        neg_one_smul, ite_smul, one_smul, zero_smul]
      rw [row_marginal S r i, neg_add_cancel])
  apply Eq.symm
  apply sub_eq_zero.mp
  simpa only [c, f, Fintype.sum_option, Option.elim_none, Option.elim_some,
    neg_one_smul, ite_smul, one_smul, zero_smul, sub_eq_add_neg, add_comm] using h

end SynchronousBinary.SolutionProjection
