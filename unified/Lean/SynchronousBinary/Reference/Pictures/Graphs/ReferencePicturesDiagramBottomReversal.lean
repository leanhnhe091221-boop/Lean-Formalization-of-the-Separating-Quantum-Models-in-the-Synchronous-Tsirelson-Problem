/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Pictures/DiagramBottomReversal.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import SynchronousBinary.Reference.Pictures.Graphs.ReferencePicturesDiagramBoundaryMoves
import SynchronousBinary.Reference.Pictures.Combinatorics.ReferencePicturesCharacterMinimal

/-! # Reversing a lower boundary preserves labels and minimality -/


namespace SynchronousBinary.Pictures.Diagram

variable {R S : Type*} {P : InvolutionPresentation R S} {w : List S}

def reverseBottom (d : Diagram P [] w) : Diagram P [] w.reverse :=
  d.adjoint.reverseDown.adjoint

theorem labels_reverseBottom_perm (d : Diagram P [] w) :
    d.reverseBottom.labels.Perm d.labels :=
  d.adjoint.reverseDown.labels_adjoint_perm.trans
    (d.adjoint.labels_reverseDown_perm.trans d.labels_adjoint_perm)

theorem size_reverseBottom (d : Diagram P [] w) : d.reverseBottom.size = d.size :=
  d.labels_reverseBottom_perm.length_eq

theorem sign_reverseBottom (d : Diagram P [] w) : d.reverseBottom.sign = d.sign :=
  (d.labels_reverseBottom_perm.map P.parity).sum_eq

theorem Minimal.reverseBottom {d : Diagram P [] w} (h : d.Minimal) : d.reverseBottom.Minimal := by
  intro e he
  let f : Diagram P [] w := e.reverseBottom.cast rfl (List.reverse_reverse w)
  have hs : f.sign = d.sign := by
    rw [sign_cast, sign_reverseBottom, he, sign_reverseBottom]
  have hn := h f hs
  simpa only [f, size_cast, size_reverseBottom] using hn

end SynchronousBinary.Pictures.Diagram
