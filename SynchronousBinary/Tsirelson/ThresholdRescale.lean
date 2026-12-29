import SynchronousBinary.Tsirelson.ThresholdScale
import SynchronousBinary.Tsirelson.AppendixAWeights
import SynchronousBinary.Tsirelson.AppendixAChart
/-! Scaling the field and following the selected inverse branch. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
namespace SynchronousBinary.Tsirelson.Threshold
open Filter _root_.SynchronousBinary.Tsirelson.Word
open scoped Topology
namespace Physical

open AppendixA Matrix Rigid
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {x : GapVector} {f : Option (Fin 8) → Site n}
  {r : GapVector → Site n → ℝ} {V : GapVector → Rigid.Mat n}
  {M R : GapVector → GapArray}

def radial (x : GapVector) (t : ℝ) : GapVector :=
  fun i => if i.val < 3 then x i else t * x i

@[simp] lemma radial_one (x : GapVector) : radial x 1 = x := by
  funext i
  simp [radial]

lemma radial_limit (x : GapVector) : Tendsto (radial x) (𝓝 1) (𝓝 x) := by
  have hc : Continuous (radial x) := by
    apply continuous_pi
    intro i
    simp only [radial]
    split <;> fun_prop
  simpa only [radial_one] using hc.tendsto 1

lemma radial_weight (h : AdmissibleAt n x) (t : ℝ) :
    physicalWeights n (radial x t) = physicalWeights n x := by
  apply Matches.physicalWeights_eq
  have hw := h.match_weights
  exact ⟨hw.u,hw.v,hw.w,hw.z,hw.sign,hw.different,rfl,rfl⟩

def atField (n : ℕ) (x : GapVector) :=
  (physicalWeights n x).field (x 3) (x 4) (x 5) (x 6) (x 7)

lemma radial_field (h : AdmissibleAt n x) (t : ℝ) :
    atField n (radial x t) = t • atField n x := by
  rw [atField,atField,radial_weight h]
  simp only [Weights.field, smul_add, smul_smul]
  rfl

/-- Physical data on a neighborhood with a moving orthogonal basis. -/
structure FrameAt (r : GapVector → Site n → ℝ) (V : GapVector → Rigid.Mat n)
    (x : GapVector) : Prop where
  adm : AdmissibleAt n x
  analytic : AnalyticAt ℝ V x
  orth : (V x)ᵀ * V x = 1
  eigen : atField n x * V x = V x * diagonal (r x)

lemma radial_frame (h : ∀ᶠ y in 𝓝 x, FrameAt r V y) (hi : Function.Injective (r x)) :
    ∀ᶠ t in 𝓝 (1:ℝ), r (radial x t) = t • r x ∧ V (radial x t) = V x := by
  have hc : ContinuousAt (fun t => V (radial x t)) 1 := by
    unfold ContinuousAt
    dsimp only
    rw [radial_one]
    exact h.self_of_nhds.analytic.continuousAt.tendsto.comp (radial_limit x)
  have hi' : Function.Injective (r (radial x 1)) := by rwa [radial_one]
  have he : ∀ᶠ t in 𝓝 (1:ℝ), (V (radial x t))ᵀ * V (radial x t) = 1 ∧
      (t • atField n x) * V (radial x t) = V (radial x t) * diagonal (r (radial x t)) := by
    filter_upwards [(radial_limit x).eventually h] with t ht
    rw [← radial_field h.self_of_nhds.adm]
    exact ⟨ht.orth,ht.eigen⟩
  simpa only [radial_one] using
    scale_frame (atField n x) (fun t => V (radial x t)) (fun t => r (radial x t)) hc hi' he

/-- Invertibility of the selected gap map ensures that scaling the eight gaps
stays on the same branch as scaling the field coefficients. -/
lemma radial_params (A : InverseChart r f M R x) {y : GapVector} (hy : y ∈ A.chart.U)
    (h : ∀ᶠ t in 𝓝 (1:ℝ), r (radial (A.params y) t) = t • r (A.params y)) :
    ∀ᶠ t in 𝓝 (1:ℝ), A.params (t • y) = radial (A.params y) t := by
  have han := selected_analytic (f := f) (A.analyticRoots y hy)
  obtain ⟨g,_,_,hl,_⟩ := gap_inverse han (A.rank y hy)
  have ht : Tendsto (fun t : ℝ => t • y) (𝓝 1) (𝓝 y) := by
    simpa using (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 1) (𝓝 1)).smul_const y
  have ht' := (A.analytic y hy).continuousAt.tendsto.comp ht
  filter_upwards [h, ht.eventually (A.chart.isOpen.mem_nhds hy), ht'.eventually hl,
    (radial_limit (A.params y)).eventually hl] with t hr hm h₁ h₂
  change g (selected r f (A.params (t • y))) = _ at h₁
  have hs : selected r f (radial (A.params y) t) = t • y := by
    funext i
    simp only [selected,hr,Pi.smul_apply,← smul_sub]
    exact congrArg (fun z : ℝ => t • z) (congrFun (A.right y hy) i)
  rw [A.right _ hm] at h₁
  rw [hs] at h₂
  exact h₁.symm.trans h₂

end Physical
end SynchronousBinary.Tsirelson.Threshold
