/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Finite/PresentedWords.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import SynchronousBinary.Reference.Finite.ReferenceFiniteWords
import Mathlib.GroupTheory.PresentedGroup

/-! Relating word evaluation to the universal quotient map of a presentation. -/



namespace SynchronousBinary.Word

theorem eval_presented {α : Type*} (rels : Set (FreeGroup α)) (r : Word α) :
    eval (PresentedGroup.of (rels := rels)) r = PresentedGroup.mk rels (FreeGroup.mk r) := by
  have hlift : FreeGroup.lift (PresentedGroup.of (rels := rels)) = PresentedGroup.mk rels := by
    apply FreeGroup.ext_hom
    intro a
    simp [PresentedGroup.of]
  unfold eval
  rw [hlift]

end SynchronousBinary.Word
