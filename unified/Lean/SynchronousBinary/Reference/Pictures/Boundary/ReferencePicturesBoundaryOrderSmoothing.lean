/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Pictures/BoundaryOrderSmoothing.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import SynchronousBinary.Reference.Pictures.Boundary.ReferencePicturesBoundaryOrder
import SynchronousBinary.Reference.Pictures.Boundary.ReferencePicturesBoundarySmoothing

/-! # Smoothing preserves the specified noncrossing boundary condition -/


namespace SynchronousBinary.Pictures.Smoothing

variable {R S : Type*} {P : InvolutionPresentation R S} {u v : List S}
variable {G H : PortGraph P u v} {circles : List S}

theorem boundaryNoncrossing_iff (d : Smoothing G H circles) :
    H.BoundaryNoncrossing ↔ G.BoundaryNoncrossing := by
  unfold PortGraph.BoundaryNoncrossing
  rw [d.boundaryNext]

end SynchronousBinary.Pictures.Smoothing
