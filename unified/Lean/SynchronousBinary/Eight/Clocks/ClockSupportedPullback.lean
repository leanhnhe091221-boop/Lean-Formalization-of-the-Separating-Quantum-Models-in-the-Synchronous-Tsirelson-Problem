import SynchronousBinary.Eight.Clocks.ClockSubspaceIsometry

/-! An actual projection supported on the partition range pulls back to a projection on the block space. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockSubspace
open ClockCoordinates
variable {I J H : Type*} [Fintype I] [Fintype J] [DecidableEq J]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem supported_projection_pullback (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (G : Space I H →L[ℂ] Space I H) (hG : IsStarProjection G)
    (hs : projection p x*G=G) :
    ∃ g : Fiber J H →L[ℂ] Fiber J H, IsStarProjection g ∧
      g=(embedding p x).adjoint.comp (G.comp (embedding p x)) ∧
      (embedding p x).comp (g.comp (embedding p x).adjoint)=G := by
  let V : Fiber J H →L[ℂ] Space I H := embedding p x
  let g : Fiber J H →L[ℂ] Fiber J H := V.adjoint.comp (G.comp V)
  have hD := projection_isStarProjection (H := H) p hp x hx hx1
  have hs' : G*projection p x=G := by
    have hh := congrArg star hs
    simpa only [star_mul,hD.isSelfAdjoint.star_eq,hG.isSelfAdjoint.star_eq] using hh
  have hleft (u : Space I H) : projection p x (G u)=G u :=
    congrArg (fun T : Space I H →L[ℂ] Space I H => T u) hs
  have hright (u : Space I H) : G (projection p x u)=G u :=
    congrArg (fun T : Space I H →L[ℂ] Space I H => T u) hs'
  have hidem (u : Space I H) : G (G u)=G u :=
    congrArg (fun T : Space I H →L[ℂ] Space I H => T u) hG.isIdempotentElem.eq
  refine ⟨g,⟨?_,?_⟩,rfl,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    change V.adjoint (G (projection p x (G (V v))))=V.adjoint (G (V v))
    rw [hleft,hidem]
  · apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    have hg : G.adjoint=G := hG.isSelfAdjoint.star_eq
    simp only [g,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,hg,
      ContinuousLinearMap.comp_assoc]
  · apply ContinuousLinearMap.ext
    intro u
    change projection p x (G (projection p x u))=G u
    rw [hright,hleft]

end SynchronousBinary.ClockSubspace
