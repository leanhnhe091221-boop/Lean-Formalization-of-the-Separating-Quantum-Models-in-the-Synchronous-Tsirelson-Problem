import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Dual

/-! Analytic inversion on Banach spaces and the critical branch on a fixed
transversal (§§7.2 and 12.1). The derivative is computed at the anchor. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open Filter Topology
set_option maxHeartbeats 900000
variable {X V W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

omit [CompleteSpace W] in
/-- The analytic inverse with both neighborhood identities. -/
theorem inverse_zero (f : V → W) (A : V ≃L[ℝ] W)
    (ha : AnalyticAt ℝ f 0) (hz : f 0 = 0)
    (hd : HasFDerivAt f (A : V →L[ℝ] W) 0) :
    ∃ g : W → V, g 0 = 0 ∧ AnalyticAt ℝ g 0 ∧
      HasFDerivAt g (A.symm : W →L[ℝ] V) 0 ∧
      (∀ᶠ x in 𝓝 (0:V), g (f x) = x) ∧
      (∀ᶠ y in 𝓝 (0:W), f (g y) = y) := by
  have hs : HasStrictFDerivAt f (A : V →L[ℝ] W) 0 := hd.fderiv ▸ ha.hasStrictFDerivAt
  let g := hs.localInverse f A 0
  have han : AnalyticAt ℝ g (f 0) :=
    (hs.toOpenPartialHomeomorph f).analyticAt_symm'
      hs.mem_toOpenPartialHomeomorph_source ha hd.fderiv
  exact ⟨g, hz ▸ hs.localInverse_apply_image, hz ▸ han,
    hz ▸ hs.to_localInverse.hasFDerivAt, hs.eventually_left_inverse,
    hz ▸ hs.eventually_right_inverse⟩

/-- Analytic implicit function theorem at zero with the full first-variation formula. -/
theorem implicit_zero (F : X × V → W) (A : V ≃L[ℝ] W)
    (ha : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hA : ∀ v, fderiv ℝ F 0 (0,v) = A v) :
    ∃ g : X → V, g 0 = 0 ∧ AnalyticAt ℝ g 0 ∧
      (∀ x, fderiv ℝ g 0 x = - A.symm (fderiv ℝ F 0 (x,0))) ∧
      (∀ᶠ x in 𝓝 (0:X), F (x,g x) = 0) ∧
      (∀ᶠ z in 𝓝 (0:X × V), F z = 0 → z.2 = g z.1) := by
  let B := (fderiv ℝ F 0).comp (ContinuousLinearMap.inl ℝ X V)
  let D := (ContinuousLinearEquiv.refl ℝ X).skewProd A B
  let H := fun z : X × V => (z.1,F z)
  have hh : AnalyticAt ℝ H 0 := ((ContinuousLinearMap.fst ℝ X V).analyticAt 0).prod ha
  have he : H 0 = 0 := Prod.ext rfl hz
  have hd : HasFDerivAt H (D : X × V →L[ℝ] X × W) 0 := by
    have hd' := (ContinuousLinearMap.fst ℝ X V).hasFDerivAt.prodMk
      ha.hasStrictFDerivAt.hasFDerivAt
    have hd'' : (ContinuousLinearMap.fst ℝ X V).prod (fderiv ℝ F 0) = D.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro z
      apply Prod.ext
      · rfl
      · change fderiv ℝ F 0 z = A z.2 + fderiv ℝ F 0 (z.1,0)
        rw [← hA, ← map_add]
        simp
    rwa [hd''] at hd'
  obtain ⟨h,h₀,hh',hdh,hl,hr⟩ := inverse_zero H D hh he hd
  let j := ContinuousLinearMap.inl ℝ X W
  let r := ContinuousLinearMap.snd ℝ X V
  let g := r ∘ h ∘ j
  have h₁ : AnalyticAt ℝ h (j 0) := by rw [map_zero]; exact hh'
  have hg : AnalyticAt ℝ g 0 := (r.analyticAt _).comp (h₁.comp (j.analyticAt _))
  refine ⟨g,by simp [g, h₀],hg,?_,?_,?_⟩
  · intro x
    have hdj : HasFDerivAt h D.symm.toContinuousLinearMap (j 0) := by rwa [map_zero]
    have hcomp := r.hasFDerivAt.comp (0:X) (hdj.comp (0:X) j.hasFDerivAt)
    unfold g
    rw [hcomp.fderiv]
    change A.symm (0 - fderiv ℝ F 0 (x,0)) = _
    rw [zero_sub,map_neg]
  · have hj : Tendsto j (𝓝 (0:X)) (𝓝 0) := by simpa using j.continuous.tendsto 0
    filter_upwards [hj.eventually hr] with x hx
    have e₁ : (h (j x)).1 = x := congrArg Prod.fst hx
    have e₂ : F (h (j x)) = 0 := congrArg Prod.snd hx
    change F (x,(h (j x)).2) = 0
    exact (congrArg F (show (x,(h (j x)).2) = h (j x) from Prod.ext e₁.symm rfl)).trans e₂
  · filter_upwards [hl] with z hz'
    intro hF
    have heq : j z.1 = H z := Prod.ext rfl hF.symm
    change z.2 = (h (j z.1)).2
    rw [heq,hz']

omit [CompleteSpace V] in
/-- The derivative restricted to the transversal is a Hessian mapping into
the continuous dual. Strict positivity implies its invertibility. -/
theorem positive_hessian_iso [FiniteDimensional ℝ V]
    (H : V →L[ℝ] (V →L[ℝ] ℝ)) (hp : ∀ x, x ≠ 0 → 0 < H x x) :
    ∃ e : V ≃L[ℝ] (V →L[ℝ] ℝ), ∀ x, e x = H x := by
  have hi : Function.Injective H := by
    intro x y h
    by_contra ne
    have hx := hp (x-y) (sub_ne_zero.mpr ne)
    rw [map_sub H,h,sub_self,zero_apply] at hx
    exact lt_irrefl _ hx
  have he : Module.finrank ℝ V = Module.finrank ℝ (V →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ)).finrank_eq,
      Module.finrank_linearMap_self]
  have hb := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
    (show Function.Injective H.toLinearMap from hi)
  exact ⟨(LinearEquiv.ofBijective H.toLinearMap ⟨hi,hb⟩).toContinuousLinearEquiv, fun _ => rfl⟩

/-- Solve the stationary equations for a jointly analytic perturbation.
Only the transverse Hessian at the unperturbed point is assumed positive. -/
theorem critical_branch [FiniteDimensional ℝ V] (F : X × V → ℝ)
    (ha : AnalyticAt ℝ F 0)
    (G : X × V → V →L[ℝ] ℝ)
    (hg : ∀ z, G z = (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ X V))
    (hz : G 0 = 0) (hp : ∀ x, x ≠ 0 → 0 < fderiv ℝ G 0 (0,x) x) :
    ∃ g : X → V, g 0 = 0 ∧ AnalyticAt ℝ g 0 ∧
      (∀ x, fderiv ℝ G 0 (x, fderiv ℝ g 0 x) = 0) ∧
      (∀ᶠ x in 𝓝 (0:X), G (x,g x) = 0) ∧
      (∀ᶠ z in 𝓝 (0:X × V), G z = 0 → z.2 = g z.1) := by
  let B := (fderiv ℝ G 0).comp (ContinuousLinearMap.inr ℝ X V)
  obtain ⟨A,hA⟩ := positive_hessian_iso B hp
  have hg' : AnalyticAt ℝ G 0 := by
    rw [funext hg]
    exact (((ContinuousLinearMap.compL ℝ V (X × V) ℝ).flip
      (ContinuousLinearMap.inr ℝ X V)).analyticAt _).comp ha.fderiv
  obtain ⟨g,h0,ha',he,hg₀,hu⟩ := implicit_zero G A hg' hz (fun x => (hA x).symm)
  refine ⟨g,h0,ha',?_,hg₀,hu⟩
  intro x
  have heq : (x,fderiv ℝ g 0 x) = (x,(0:V)) + (0,fderiv ℝ g 0 x) := by simp
  rw [heq,map_add]
  change _ + B (fderiv ℝ g 0 x) = _
  rw [←hA, he, map_neg, A.apply_symm_apply, add_neg_cancel]

end SynchronousBinary.Tsirelson.Response
