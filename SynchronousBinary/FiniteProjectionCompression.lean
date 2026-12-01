import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Exact finite-dimensional projection models on prescribed finite-dimensional supports. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
open ContinuousLinearMap
open scoped InnerProductSpace
variable {I H : Type*} [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Projecting onto `P(U)` agrees with `P` on `U`. -/
theorem projection_on_image_agrees (P : H →L[ℂ] H) (hP : IsStarProjection P)
    (U : Submodule ℂ H) [FiniteDimensional ℂ U] (x : H) (hx : x ∈ U) :
    (U.map P.toLinearMap).starProjection x = P x := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨x, hx, rfl⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hs : inner ℂ (P (x - P x)) z = inner ℂ (x - P x) (P z) :=
      hP.isSelfAdjoint.isSymmetric _ _
    have hi : P (P x) = P x := congrArg (fun T : H →L[ℂ] H => T x) hP.isIdempotentElem.eq
    rw [map_sub, hi, sub_self, inner_zero_left] at hs
    exact hs.symm

/-- Restrict an orthogonal projection whose range lies inside the finite carrier. -/
def projectionInCarrier (W V : Submodule ℂ H) [W.HasOrthogonalProjection] (hWV : W ≤ V) :
    V →L[ℂ] V :=
  (W.starProjection.comp V.subtypeL).codRestrict V
    (fun x => hWV (W.starProjection_apply_mem (x : H)))

@[simp]
theorem projectionInCarrier_coe (W V : Submodule ℂ H) [W.HasOrthogonalProjection]
    (hWV : W ≤ V) (x : V) :
    (projectionInCarrier W V hWV x : H) = W.starProjection (x : H) := rfl

theorem projectionInCarrier_isSymmetricProjection (W V : Submodule ℂ H)
    [W.HasOrthogonalProjection] (hWV : W ≤ V) :
    (projectionInCarrier W V hWV).IsSymmetricProjection := by
  constructor
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    change W.starProjection (W.starProjection (x : H)) = W.starProjection (x : H)
    exact W.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem _)
  · intro x y
    change inner ℂ (W.starProjection (x : H)) (y : H) =
      inner ℂ (x : H) (W.starProjection (y : H))
    exact W.inner_starProjection_left_eq_right _ _

/-- A finite family of projections has a finite-dimensional projection model that
agrees exactly with all operators on the prescribed support. -/
theorem exists_finite_projection_compression
    (P : I → H →L[ℂ] H) (hP : ∀ i, IsStarProjection (P i))
    (U : Submodule ℂ H) [FiniteDimensional ℂ U] :
    ∃ (V : Submodule ℂ H), FiniteDimensional ℂ V ∧
      ∃ (hUV : U ≤ V) (Q : I → V →L[ℂ] V),
        (∀ i, (Q i).IsSymmetricProjection) ∧
        ∀ i (x : U), (Q i ⟨x, hUV x.property⟩ : H) = P i x := by
  let W : I → Submodule ℂ H := fun i => U.map (P i).toLinearMap
  let V : Submodule ℂ H := U ⊔ ⨆ i, W i
  have hUV : U ≤ V := le_sup_left
  have hWV (i : I) : W i ≤ V := (le_iSup W i).trans le_sup_right
  let Q : I → V →L[ℂ] V := fun i => projectionInCarrier (W i) V (hWV i)
  refine ⟨V, inferInstance, hUV, Q, fun i => projectionInCarrier_isSymmetricProjection _ _ _, ?_⟩
  intro i x
  exact projection_on_image_agrees (P i) (hP i) U x x.property

end SynchronousBinary.GrowthAnalysis
