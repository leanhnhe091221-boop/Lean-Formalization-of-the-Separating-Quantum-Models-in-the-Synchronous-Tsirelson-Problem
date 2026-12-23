/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Groups/CentralCommutatorIntegerPowers.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Group.Commute.Basic

/-! Integer powers of a commutator which commutes with both factors. -/


namespace SynchronousBinary

open scoped commutatorElement

variable {G : Type*} [Group G]

theorem centralCommutator_pow_left {a b : G} (h : Commute a ⁅a, b⁆) (n : ℕ) :
    ⁅a, b⁆^n=⁅a^n,b⁆ := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        ⁅a,b⁆^(n+1) = ⁅a,b⁆^n*⁅a,b⁆ := pow_succ _ _
        _ = (a*⁅a,b⁆^n*a⁻¹)*⁅a,b⁆ := by
          rw [(h.pow_right n).eq]
          simp only [mul_assoc,mul_inv_cancel_left]
        _ = ⁅a*a^n,b⁆ := by rw [commutatorElement_mul_left_eq_conj_mul,← ih]
        _ = ⁅a^(n+1),b⁆ := by rw [pow_succ']

theorem centralCommutator_inv_left {a b : G} (h : Commute a ⁅a, b⁆) :
    ⁅a⁻¹, b⁆ = ⁅a, b⁆⁻¹ := by
  rw [commutatorElement_inv_left, ← commutatorElement_inv,
    (h.inv_left.inv_right).eq, inv_mul_cancel_right]

theorem centralCommutator_zpow_left {a b : G} (h : Commute a ⁅a, b⁆) (m : ℤ) :
    ⁅a ^ m, b⁆ = ⁅a, b⁆ ^ m := by
  cases m with
  | ofNat n =>
      change ⁅a ^ (n : ℤ), b⁆ = ⁅a, b⁆ ^ (n : ℤ)
      simpa only [zpow_natCast] using (centralCommutator_pow_left h n).symm
  | negSucc n =>
      simp only [zpow_negSucc]
      have hn : Commute (a ^ (n + 1)) ⁅a ^ (n + 1), b⁆ := by
        rw [← centralCommutator_pow_left h]
        exact h.pow_pow _ _
      rw [centralCommutator_inv_left hn, ← centralCommutator_pow_left h]

theorem centralCommutator_zpow_right {a b : G} (h : Commute b ⁅a, b⁆) (m : ℤ) :
    ⁅a, b ^ m⁆ = ⁅a, b⁆ ^ m := by
  have hs : Commute b ⁅b, a⁆ := by
    rw [← commutatorElement_inv]
    exact h.inv_right
  have hz := centralCommutator_zpow_left hs m
  have hi := congrArg Inv.inv hz
  simpa only [← inv_zpow, commutatorElement_inv] using hi

theorem centralCommutator_zpow_zpow {a b : G}
    (ha : Commute a ⁅a, b⁆) (hb : Commute b ⁅a, b⁆) (m n : ℤ) :
    ⁅a ^ m, b ^ n⁆ = ⁅a, b⁆ ^ (m * n) := by
  have hb' : Commute b ⁅a ^ m, b⁆ := by
    rw [centralCommutator_zpow_left ha]
    exact hb.zpow_right m
  rw [centralCommutator_zpow_right hb', centralCommutator_zpow_left ha, zpow_mul]

end SynchronousBinary
