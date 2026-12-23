/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Groups/FiniteCommutingClosure.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! Finite commuting torsion generators give an actual finite subgroup. -/


namespace SynchronousBinary

open scoped IsMulCommutative

theorem commutingClosure_isMulCommutative {G : Type*} [Group G] {S : Set G}
    (hcomm : S.Pairwise Commute) : IsMulCommutative (Subgroup.closure S) :=
  Subgroup.isMulCommutative_closure (by
    intro a ha b hb
    by_cases hab : a = b
    · subst b; rfl
    · exact hcomm ha hb hab)

theorem subgroup_normal_of_le_center {G : Type*} [Group G] {N : Subgroup G}
    (hN : N ≤ Subgroup.center G) : N.Normal :=
  ⟨fun a ha b => by simpa [Subgroup.mem_center_iff.mp (hN ha) b] using ha⟩

theorem commutingClosure_pow {G : Type*} [Group G] {S : Set G}
    (hcomm : S.Pairwise Commute) (p : Nat) (hpow : ∀ x ∈ S, x ^ p = 1)
    (x : G) (hx : x ∈ Subgroup.closure S) : x ^ p = 1 := by
  let : IsMulCommutative (Subgroup.closure S) := commutingClosure_isMulCommutative hcomm
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact hpow x hx
  | one => exact one_pow p
  | mul x y hx hy ihx ihy =>
      have hxy : Commute x y := congrArg Subtype.val
        (mul_comm (⟨x, hx⟩ : Subgroup.closure S) (⟨y, hy⟩ : Subgroup.closure S))
      rw [hxy.mul_pow, ihx, ihy, one_mul]
  | inv x hx ih => rw [inv_pow, ih, inv_one]

theorem commutingClosure_finite {G : Type*} [Group G] {S : Set G}
    (hS : S.Finite) (hcomm : S.Pairwise Commute) (p : Nat) (hp : 0 < p)
    (hpow : ∀ x ∈ S, x ^ p = 1) : Finite (Subgroup.closure S) := by
  let : Finite S := hS.to_subtype
  let : IsMulCommutative (Subgroup.closure S) := commutingClosure_isMulCommutative hcomm
  exact CommGroup.finite_of_fg_isMulTorsion (Subgroup.closure S) (fun x =>
    isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp, Subtype.ext (commutingClosure_pow hcomm p hpow x.val x.property)⟩)

theorem finite_of_commuting_generators {G : Type*} [Group G] {S : Set G}
    (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) (hcomm : S.Pairwise Commute)
    (p : Nat) (hp : 0 < p) (hpow : ∀ x ∈ S, x ^ p = 1) : Finite G := by
  have hf := commutingClosure_finite hS hcomm p hp hpow
  rw [hgen] at hf
  let : Finite (⊤ : Subgroup G) := hf
  exact Finite.of_equiv (⊤ : Subgroup G) Subgroup.topEquiv.toEquiv

end SynchronousBinary
