import SynchronousBinary.Reference.Models.ReferenceQuantumRegularCentralState
import SynchronousBinary.Reference.Groups.ReferenceGroupsSolutionGroup
import SynchronousBinary.Shared.Projections.ProjectionMeasurementRelations
import SynchronousBinary.Shared.Correlations.CommutingStrategyRealization

/-! The finite synchronous projection family supplied by a nontrivial
central involution in a three-variable solution group. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.SolutionProjection
open Quantum
open scoped ComplexOrder

abbrev Outcome := Fin 3 → ZMod 2
abbrev Index (R C : Type*) := C ⊕ (R × Outcome)
abbrev Space {R C : Type*} (S : SparseSystem R C) := GroupHilbert (SolutionGroup.GroupOf S)

variable {R C : Type*} (S : SparseSystem R C)

def state : Space S := GroupHilbert.centralState (SolutionGroup.J S)
def leftObservable (c : C) : Space S →L[ℂ] Space S := GroupHilbert.left (SolutionGroup.x S c)
def rightObservable (c : C) : Space S →L[ℂ] Space S := GroupHilbert.right (SolutionGroup.x S c)

theorem left_selfAdjoint (c : C) : IsSelfAdjoint (leftObservable S c) :=
  GroupHilbert.left_selfAdjoint _ (SolutionGroup.x_sq S c)
theorem right_selfAdjoint (c : C) : IsSelfAdjoint (rightObservable S c) :=
  GroupHilbert.right_selfAdjoint _ (SolutionGroup.x_sq S c)
theorem left_square (c : C) : leftObservable S c * leftObservable S c = 1 :=
  GroupHilbert.left_square _ (SolutionGroup.x_sq S c)
theorem right_square (c : C) : rightObservable S c * rightObservable S c = 1 :=
  GroupHilbert.right_square _ (SolutionGroup.x_sq S c)
theorem cross (c d : C) : Commute (leftObservable S c) (rightObservable S d) :=
  GroupHilbert.left_right_commute _ _

theorem left_row_commute (r : R) (i j : Fin 3) :
    Commute (leftObservable S (S.column r i)) (leftObservable S (S.column r j)) := by
  have h := congrArg GroupHilbert.left (SolutionGroup.row_commutes S r i j).eq
  simpa only [Commute, SemiconjBy, leftObservable, GroupHilbert.left_mul] using h
theorem right_row_commute (r : R) (i j : Fin 3) :
    Commute (rightObservable S (S.column r i)) (rightObservable S (S.column r j)) := by
  have h := congrArg GroupHilbert.right (SolutionGroup.row_commutes S r i j).eq
  simpa only [Commute, SemiconjBy, rightObservable, GroupHilbert.right_mul] using h

def leftRow (r : R) : ProjectiveMeasurement (Space S) Outcome :=
  tripleMeasurement (fun i => leftObservable S (S.column r i))
    (fun i => left_selfAdjoint S _) (fun i => left_square S _) (left_row_commute S r)
def rightRow (r : R) : ProjectiveMeasurement (Space S) Outcome :=
  tripleMeasurement (fun i => rightObservable S (S.column r i))
    (fun i => right_selfAdjoint S _) (fun i => right_square S _) (right_row_commute S r)

def leftFamily : Index R C → Space S →L[ℂ] Space S
  | .inl c => bitProjection (leftObservable S c) 1
  | .inr (r, a) => (leftRow S r).proj a
def rightFamily : Index R C → Space S →L[ℂ] Space S
  | .inl c => bitProjection (rightObservable S c) 1
  | .inr (r, a) => (rightRow S r).proj a

theorem left_projection (i : Index R C) : IsStarProjection (leftFamily S i) := by
  cases i with
  | inl c => exact (binaryMeasurement _ (left_selfAdjoint S c) (left_square S c)).isProjection 1
  | inr ra => exact (leftRow S ra.1).isProjection ra.2
theorem right_projection (i : Index R C) : IsStarProjection (rightFamily S i) := by
  cases i with
  | inl c => exact (binaryMeasurement _ (right_selfAdjoint S c) (right_square S c)).isProjection 1
  | inr ra => exact (rightRow S ra.1).isProjection ra.2

theorem left_family_commute_right (i : Index R C) (c : C) :
    Commute (leftFamily S i) (rightObservable S c) := by
  cases i with
  | inl d => exact bitProjection_commute _ _ (cross S d c) 1
  | inr ra => exact tripleMeasurement_commute _ _ _ _ ra.2 _ (fun j => cross S _ c)

theorem family_cross (i j : Index R C) : Commute (leftFamily S i) (rightFamily S j) := by
  cases j with
  | inl c => exact (bitProjection_commute _ _ (left_family_commute_right S i c).symm 1).symm
  | inr ra => exact (tripleMeasurement_commute _ _ _ _ ra.2 _
      (fun j => (left_family_commute_right S i (S.column ra.1 j)).symm)).symm

theorem observable_mirror (c : C) : leftObservable S c (state S) = rightObservable S c (state S) :=
  GroupHilbert.left_right_centralState _ _ (SolutionGroup.x_sq S c) (SolutionGroup.J_commutes_x S c)

theorem family_mirror (i : Index R C) : leftFamily S i (state S) = rightFamily S i (state S) := by
  cases i with
  | inl c => exact bitProjection_mirror _ _ _ (observable_mirror S c) 1
  | inr ra =>
    exact tripleMeasurement_mirror
      (fun i => leftObservable S (S.column ra.1 i))
      (fun i => rightObservable S (S.column ra.1 i)) _ _ _ _ _ _
      (fun i j => cross S _ _) (state S) (fun i => observable_mirror S _) ra.2

theorem finite_realization (hJ : SolutionGroup.J S ≠ 1) :
    Nonempty (TracialWords.FiniteVonNeumannRealization
      (fun w : List (Index R C) => inner ℂ (state S) ((w.map (leftFamily S)).prod (state S)))) := by
  obtain ⟨r, _⟩ := CommutingStrategy.exists_finite_tracial_realization
    (leftFamily S) (rightFamily S) (state S) (GroupHilbert.centralState_norm _ hJ)
    (left_projection S) (right_projection S) (family_cross S)
    (synchronous_table_of_mirror _ _ _ (left_projection S) (family_mirror S))
  exact ⟨r⟩

theorem row_marginal (r : R) (i : Fin 3) :
    leftFamily S (.inl (S.column r i)) =
      ∑ a : Outcome, if a i = 1 then leftFamily S (.inr (r, a)) else 0 :=
  tripleMeasurement_negative_marginal (fun j => leftObservable S (S.column r j))
    (fun j => left_selfAdjoint S _) (fun j => left_square S _) (left_row_commute S r) i

theorem row_product_state (r : R) :
    (leftObservable S (S.column r 0) * leftObservable S (S.column r 1) *
      leftObservable S (S.column r 2)) (state S) = bitSign (S.rhs r) • state S := by
  change (GroupHilbert.left (SolutionGroup.x S (S.column r 0)) *
    GroupHilbert.left (SolutionGroup.x S (S.column r 1)) *
    GroupHilbert.left (SolutionGroup.x S (S.column r 2)))
    (GroupHilbert.centralState (SolutionGroup.J S)) = _
  rw [← GroupHilbert.left_mul, ← GroupHilbert.left_mul, SolutionGroup.row_product]
  rcases bit_cases (S.rhs r) with hb | hb
  · simp [hb, GroupHilbert.left_one, bitSign_zero, state]
  · simp [hb, GroupHilbert.left_centralState _ (SolutionGroup.J_sq S), bitSign_one, state]

theorem wrong_parity_vector_zero (r : R) (a : Outcome) (ha : (∑ i, a i) ≠ S.rhs r) :
    leftFamily S (.inr (r, a)) (state S) = 0 := by
  let U (i : Fin 3) := leftObservable S (S.column r i)
  let P := (leftRow S r).proj a
  have he : (U 0 * U 1 * U 2) (P (state S)) = bitSign (∑ i, a i) • P (state S) :=
    congrArg (fun T : Space S →L[ℂ] Space S => T (state S))
      (tripleMeasurement_product_eigen U _ _ _ a)
  have hc (i : Fin 3) : Commute P (U i) :=
    tripleMeasurement_commute U _ _ _ a (U i) (fun j => left_row_commute S r j i)
  have he' : (U 0 * U 1 * U 2) (P (state S)) = bitSign (S.rhs r) • P (state S) := by
    calc
      _ = P ((U 0 * U 1 * U 2) (state S)) :=
        congrArg (fun T : Space S →L[ℂ] Space S => T (state S))
          (((hc 0).mul_right (hc 1)).mul_right (hc 2)).eq.symm
      _ = _ := by rw [show (U 0 * U 1 * U 2) (state S) = _ from row_product_state S r, map_smul]
  have hz : (bitSign (∑ i, a i) - bitSign (S.rhs r)) • P (state S) = 0 := by
    rw [sub_smul, ← he, he', sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (bitSign_injective.ne ha))

end SynchronousBinary.SolutionProjection
