/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Finite/WordSubgroup.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import SynchronousBinary.Reference.Finite.ReferenceFiniteWords
import Mathlib.Algebra.Group.Subgroup.Finite

/-! A word in subgroup generators evaluates in that subgroup, for either sign. -/


namespace SynchronousBinary.Word

theorem eval_mem {α G : Type*} [Group G] (H : Subgroup G) (f : α → G) (w : Word α)
    (hw : ∀ a ∈ w, f a.1 ∈ H) : eval f w ∈ H := by
  rw [eval, FreeGroup.lift_mk]
  apply H.list_prod_mem
  intro x hx
  obtain ⟨⟨g, b⟩, ha, rfl⟩ := List.mem_map.mp hx
  cases b with
  | false => exact H.inv_mem (hw _ ha)
  | true => exact hw _ ha

end SynchronousBinary.Word
