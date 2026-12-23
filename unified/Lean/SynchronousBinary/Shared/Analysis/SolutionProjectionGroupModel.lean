import SynchronousBinary.Shared.Analysis.SolutionProjectionMomentTransfer
import Mathlib.Tactic.NoncommRing

/-! Reconstruct an actual solution-group representation from the transferred
projection partitions. The central generator is the negative identity. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
noncomputable section
namespace SynchronousBinary.SolutionProjection
open Quantum
open scoped ComplexOrder

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem reflection_square (P : B) (hP : IsStarProjection P) :
    (1 - P - P) * (1 - P - P) = 1 := by
  calc
    _ = 1 - 4 * P + 4 * (P * P) := by noncomm_ring
    _ = 1 := by rw [hP.isIdempotentElem.eq]; noncomm_ring

def reflection (P : B) (hP : IsStarProjection P) : unitary B :=
  ⟨1 - P - P, by
    have hs : star (1 - P - P) = 1 - P - P := by
      simp only [star_sub, star_one, hP.isSelfAdjoint.star_eq]
    constructor <;> change _ = 1 <;> rw [hs] <;> exact reflection_square P hP⟩

theorem weighted_partition_mul {ι : Type*} [Fintype ι] (P : ι → B)
    (hP : ∀ i, IsStarProjection (P i)) (ho : ∀ i j, i ≠ j → P i * P j = 0)
    (f g : ι → ℂ) :
    (∑ i, f i • P i) * (∑ i, g i • P i) = ∑ i, (f i * g i) • P i := by
  classical
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_mul_assoc, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul]
  rw [Finset.sum_eq_single i]
  · rw [(hP i).isIdempotentElem.eq, mul_comm (g i) (f i)]
  · intro j _ hji
    rw [ho i j hji.symm, smul_zero]
  · simp

theorem reflection_eq_row_sum (P : Outcome → B) (hs : (∑ a, P a) = 1)
    (p : B) (i : Fin 3) (hm : p = ∑ a, if a i = 1 then P a else 0) :
    1 - p - p = ∑ a, bitSign (a i) • P a := by
  symm
  calc
    _ = ∑ a, (P a - (if a i = 1 then P a else 0) - (if a i = 1 then P a else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      rcases bit_cases (a i) with ha | ha <;> simp [bitSign, ha] <;> abel
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hs, ← hm]

theorem row_sum_commute (P : Outcome → B) (hP : ∀ a, IsStarProjection (P a))
    (ho : ∀ a b, a ≠ b → P a * P b = 0) (i j : Fin 3) :
    Commute (∑ a, bitSign (a i) • P a) (∑ a, bitSign (a j) • P a) := by
  change _ = _
  rw [weighted_partition_mul P hP ho, weighted_partition_mul P hP ho]
  simp only [mul_comm]

theorem row_sum_product (P : Outcome → B) (hP : ∀ a, IsStarProjection (P a))
    (ho : ∀ a b, a ≠ b → P a * P b = 0) (hs : (∑ a, P a) = 1)
    (b : ZMod 2) (hz : ∀ a, (∑ i, a i) ≠ b → P a = 0) :
    (∑ a, bitSign (a 0) • P a) * (∑ a, bitSign (a 1) • P a) *
      (∑ a, bitSign (a 2) • P a) = if b = 1 then -1 else 1 := by
  rw [weighted_partition_mul P hP ho, weighted_partition_mul P hP ho]
  have he : (∑ a, (bitSign (a 0) * bitSign (a 1) * bitSign (a 2)) • P a) =
      ∑ a, bitSign b • P a := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : (∑ i, a i) = b
    · have hh : a 0 + a 1 + a 2 = b := by simpa [Fin.sum_univ_succ, add_assoc] using ha
      rw [← bitSign_add, ← bitSign_add, hh]
    · rw [hz a ha, smul_zero, smul_zero]
  rw [he, ← Finset.smul_sum, hs]
  rcases bit_cases b with rfl | rfl <;> simp [bitSign]

variable {R C : Type*} (S : SparseSystem R C)

def modelOfProjectionRelations (Q : Index R C → B) (hQ : ∀ i, IsStarProjection (Q i))
    (hs : ∀ r, (∑ a : Outcome, Q (.inr (r, a))) = 1)
    (ho : ∀ r (a b : Outcome), a ≠ b → Q (.inr (r, a)) * Q (.inr (r, b)) = 0)
    (hm : ∀ r i, Q (.inl (S.column r i)) = ∑ a : Outcome, if a i = 1 then Q (.inr (r, a)) else 0)
    (hz : ∀ r (a : Outcome), (∑ i, a i) ≠ S.rhs r → Q (.inr (r, a)) = 0) :
    SolutionGroup.Model S (unitary B) where
  j := -1
  x c := reflection (Q (.inl c)) (hQ _)
  j_square := by apply Subtype.ext; simp
  x_square c := by apply Subtype.ext; exact reflection_square _ (hQ _)
  j_commutes c := by change _ = _; apply Subtype.ext; simp
  row_commutes r i j := by
    change _ = _
    apply Subtype.ext
    change (1 - Q (.inl (S.column r i)) - Q (.inl (S.column r i))) *
      (1 - Q (.inl (S.column r j)) - Q (.inl (S.column r j))) =
      (1 - Q (.inl (S.column r j)) - Q (.inl (S.column r j))) *
      (1 - Q (.inl (S.column r i)) - Q (.inl (S.column r i)))
    rw [reflection_eq_row_sum _ (hs r) _ i (hm r i),
      reflection_eq_row_sum _ (hs r) _ j (hm r j)]
    exact (row_sum_commute _ (fun a => hQ _) (ho r) i j).eq
  row_product r := by
    apply Subtype.ext
    change ((1 - Q (.inl (S.column r 0)) - Q (.inl (S.column r 0))) *
      (1 - Q (.inl (S.column r 1)) - Q (.inl (S.column r 1)))) *
      (1 - Q (.inl (S.column r 2)) - Q (.inl (S.column r 2))) = _
    rw [reflection_eq_row_sum _ (hs r) _ 0 (hm r 0),
      reflection_eq_row_sum _ (hs r) _ 1 (hm r 1),
      reflection_eq_row_sum _ (hs r) _ 2 (hm r 2)]
    convert row_sum_product (fun a => Q (.inr (r, a))) (fun a => hQ _)
      (ho r) (hs r) (S.rhs r) (hz r) using 1 <;>
      split_ifs <;> rfl

theorem representation_of_pair_moments (hJ : SolutionGroup.J S ≠ 1)
    (σ : B →ₚ[ℂ] ℂ) (hσ : σ 1 = 1)
    (htr : ∀ x y : B, σ (x * y) = σ (y * x))
    (hfaith : ∀ x : B, σ (star x * x) = 0 → x = 0)
    (Q : Index R C → B) (hQ : ∀ i, IsStarProjection (Q i))
    (hm : ∀ i j, (σ (Q i * Q j)).re =
      (inner ℂ (state S) ((leftFamily S i * leftFamily S j) (state S))).re) :
    ∃ φ : SolutionGroup.GroupOf S →* unitary B, φ (SolutionGroup.J S) = -1 := by
  let M := modelOfProjectionRelations S Q hQ
    (transferred_row_sum S σ hσ hfaith Q hQ hm hJ)
    (transferred_row_orthogonal S σ htr hfaith Q hQ hm)
    (transferred_row_marginal S σ hfaith Q hQ hm)
    (transferred_wrong_parity_zero S σ htr hfaith Q hQ hm)
  exact ⟨M.toHom, M.toHom_J⟩

end SynchronousBinary.SolutionProjection
