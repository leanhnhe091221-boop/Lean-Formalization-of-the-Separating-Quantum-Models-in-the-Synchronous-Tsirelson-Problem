import SynchronousBinary.Tsirelson.ResponseAnalytic
import SynchronousBinary.Tsirelson.ArithmeticLine

/-! Local analytic inverse of the gap map and preservation of its
differential rank throughout a smaller open set. -/
noncomputable section
set_option maxHeartbeats 650000
namespace SynchronousBinary.Tsirelson.AppendixA
open Filter Topology Word
variable {F : GapVector → GapVector} {x : GapVector}

theorem gap_inverse (ha : AnalyticAt ℝ F x) (hi : Function.Injective (fderiv ℝ F x)) :
    ∃ g : GapVector → GapVector, g (F x) = x ∧ AnalyticAt ℝ g (F x) ∧
      (∀ᶠ y in 𝓝 x, g (F y) = y) ∧
      ∀ᶠ z in 𝓝 (F x), F (g z) = z ∧ AnalyticAt ℝ g z ∧ AnalyticAt ℝ F (g z) ∧
        Function.Injective (fderiv ℝ F (g z)) := by
  let D := (fderiv ℝ F x).toLinearMap
  have hi' : Function.Injective D := hi
  let A := (LinearEquiv.ofBijective D ⟨hi',LinearMap.injective_iff_surjective.mp hi'⟩).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt F (A : GapVector →L[ℝ] GapVector) x := ha.hasStrictFDerivAt
  let g := hd.localInverse F A x
  have hg : AnalyticAt ℝ g (F x) :=
    (hd.toOpenPartialHomeomorph F).analyticAt_symm'
      hd.mem_toOpenPartialHomeomorph_source ha hd.hasFDerivAt.fderiv
  have he : g (F x) = x := hd.localInverse_apply_image
  have ht : Tendsto g (𝓝 (F x)) (𝓝 x) := by
    have h := hg.continuousAt.tendsto
    rwa [he] at h
  have hl : ∀ᶠ y in 𝓝 x, g (F y) = y := hd.eventually_left_inverse
  refine ⟨g,he,hg,hl,?_⟩
  filter_upwards [hd.eventually_right_inverse, hg.eventually_analyticAt,
    ht.eventually ha.eventually_analyticAt, ht.eventually hl.eventually_nhds]
    with z hz hga hfa hle
  have hez : F (g z) = z := hz
  refine ⟨hez,hga,hfa,?_⟩
  have h₁ : DifferentiableAt ℝ g (F (g z)) := by rw [hez]; exact hga.differentiableAt
  have h₂ : g ∘ F =ᶠ[𝓝 (g z)] id := hle
  have h₃ := h₂.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ h₁ hfa.differentiableAt,fderiv_id] at h₃
  intro u v huv
  have e := congrArg (fderiv ℝ g (F (g z))) huv
  change ((fderiv ℝ g (F (g z))).comp (fderiv ℝ F (g z))) u =
    ((fderiv ℝ g (F (g z))).comp (fderiv ℝ F (g z))) v at e
  rw [h₃] at e
  exact e

end SynchronousBinary.Tsirelson.AppendixA
