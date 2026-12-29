import SynchronousBinary.Tsirelson.FlowSectionVaryingResidual

/-! The derivative in the unknown pair is triangular with identity on
the diagonal, even for an infinite varying family. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow.Varying
open Filter Topology
open scoped ENNReal
set_option maxHeartbeats 1300000
variable {ι : Type*} {A : ι → Type*}
  [∀ j, NormedRing (A j)] [∀ j, NormedAlgebra ℝ (A j)] [∀ j, StarRing (A j)]
  [∀ j, NormOneClass (A j)]
  (F : Varying A)
local notation "Z∞" => lp A ∞
variable (J S : lp A ∞ →L[ℝ] lp A ∞)
variable (J₀ S₀ : ∀ j, A j →L[ℝ] A j)
variable (hJ : ∀ x j, J x j = J₀ j (x j)) (hS : ∀ x j, S x j = S₀ j (x j))
variable [∀ j, CompleteSpace (A j)]


omit [∀ j, CompleteSpace (A j)] in
@[simp] theorem C_zero : F.C 0 0 = 0 := by
  apply lp.ext
  funext j
  rw [C_ev F F.good_zero]
  exact (F.F j).C_zero

include hJ hS

theorem deriv_residual (x v g : Z∞) :
    fderiv ℝ (F.residual J S) 0 (x,v,g) =
      (v,g - ((1/2:ℝ) • F.C 0 (F.P (x + J v)) + S (F.C 0 (F.P v)))) := by
  apply Prod.ext
  · exact lp.ext (funext fun j => congrArg Prod.fst
      (F.deriv_residual_ev J S J₀ S₀ hJ hS x v g j))
  apply lp.ext
  funext j
  change _ = g j - ((1/2:ℝ) • F.C 0 (F.P (x + J v)) j + S (F.C 0 (F.P v)) j)
  rw [hS, C_ev F F.good_zero, C_ev F F.good_zero, P_apply, lp.coeFn_add, Pi.add_apply, hJ]
  exact congrArg Prod.snd (F.deriv_residual_ev J S J₀ S₀ hJ hS x v g j)

theorem solver :
    ∃ g : Z∞ → Z∞ × Z∞, g 0 = 0 ∧ AnalyticAt ℝ g 0 ∧
      (∀ x, fderiv ℝ g 0 x = (0, (1/2:ℝ) • F.C 0 (F.P x))) ∧
      (∀ᶠ x in 𝓝 (0:Z∞), F.residual J S (x,g x) = 0) ∧
      (∀ᶠ z in 𝓝 (0:Z∞ × Z∞ × Z∞), F.residual J S z = 0 → z.2 = g z.1) := by
  let B := ((ContinuousLinearMap.snd ℝ Z∞ Z∞).comp (fderiv ℝ (F.residual J S) 0)).comp
    ((ContinuousLinearMap.inr ℝ Z∞ (Z∞ × Z∞)).comp (ContinuousLinearMap.inl ℝ Z∞ Z∞))
  let D := (ContinuousLinearEquiv.refl ℝ Z∞).skewProd (ContinuousLinearEquiv.refl ℝ Z∞) B
  have hD : ∀ v, fderiv ℝ (F.residual J S) 0 (0,v) = D v := by
    rintro ⟨v,g⟩
    change _ = (v,g + (fderiv ℝ (F.residual J S) 0 (0,v,0)).2)
    rw [deriv_residual F J S J₀ S₀ hJ hS,deriv_residual F J S J₀ S₀ hJ hS]
    simp [sub_eq_add_neg]
  obtain ⟨g,hg,ha,hd,he,hu⟩ := implicit_zero _ D (F.analytic_residual J S) (F.residual_zero J S) hD
  refine ⟨g,hg,ha,?_,he,hu⟩
  intro x
  rw [hd]
  change -D.symm (fderiv ℝ (F.residual J S) 0 (x,0,0)) = _
  rw [deriv_residual F J S J₀ S₀ hJ hS]
  simp [D]

omit [∀ j, CompleteSpace (A j)] in
private theorem residual_zero_iff (z : Z∞ × Z∞ × Z∞) (h : F.Good (F.X J z)) :
    F.residual J S z = 0 ↔ ∀ j,
      (F.F j).residual (J₀ j) (S₀ j) (z.1 j,z.2.1 j,z.2.2 j) = 0 := by
  simp_rw [← F.residual_ev J S J₀ S₀ hJ hS z h]
  constructor
  · intro e j
    rw [e]
    rfl
  intro e
  exact Prod.ext (lp.ext (funext fun j => congrArg Prod.fst (e j)))
    (lp.ext (funext fun j => congrArg Prod.snd (e j)))

variable [∀ j, NormedStarGroup (A j)] [∀ j, StarModule ℝ (A j)]

theorem solve (hJs : ∀ j x, J₀ j (star x) = star (J₀ j x))
    (hSs : ∀ j x, S₀ j (star x) = star (S₀ j x)) :
    ∃ V G : Z∞ → Z∞, V 0 = 0 ∧ G 0 = 0 ∧ AnalyticAt ℝ V 0 ∧ AnalyticAt ℝ G 0 ∧
      (∀ x, fderiv ℝ V 0 x = 0) ∧ (∀ x, fderiv ℝ G 0 x = (1/2:ℝ) • F.C 0 (F.P x)) ∧
      ∀ᶠ a in 𝓝 (0:Z∞), star a = a → star (V a) = V a ∧ star (G a) = -G a ∧
        ∀ j, (F.F j).residual (J₀ j) (S₀ j) (a j,V a j,G a j) = 0 := by
  obtain ⟨g,h0,ha,hd,he,hu⟩ := F.solver J S J₀ S₀ hJ hS
  let V := fun x => (g x).1
  let G := fun x => (g x).2
  have hv : AnalyticAt ℝ V 0 := ((ContinuousLinearMap.fst ℝ Z∞ Z∞).analyticAt _).comp ha
  have hg : AnalyticAt ℝ G 0 := ((ContinuousLinearMap.snd ℝ Z∞ Z∞).analyticAt _).comp ha
  refine ⟨V,G,by simp [V,h0],by simp [G,h0],hv,hg,?_,?_,?_⟩
  · intro a
    have H := (ContinuousLinearMap.fst ℝ Z∞ Z∞).hasFDerivAt.comp 0 ha.hasStrictFDerivAt.hasFDerivAt
    change fderiv ℝ (ContinuousLinearMap.fst ℝ Z∞ Z∞ ∘ g) 0 a = _
    rw [H.fderiv,ContinuousLinearMap.comp_apply,hd]; rfl
  · intro a
    have H := (ContinuousLinearMap.snd ℝ Z∞ Z∞).hasFDerivAt.comp 0 ha.hasStrictFDerivAt.hasFDerivAt
    change fderiv ℝ (ContinuousLinearMap.snd ℝ Z∞ Z∞ ∘ g) 0 a = _
    rw [H.fderiv,ContinuousLinearMap.comp_apply,hd]; rfl
  have htv : Tendsto V (𝓝 0) (𝓝 0) := by simpa [V,h0] using hv.continuousAt.tendsto
  have htg : Tendsto G (𝓝 0) (𝓝 0) := by simpa [G,h0] using hg.continuousAt.tendsto
  have htr : Tendsto (fun a => (a,star (V a),-star (G a))) (𝓝 (0:Z∞)) (𝓝 0) := by
    simpa using! (tendsto_id : Tendsto id (𝓝 (0:Z∞)) (𝓝 0)).prodMk_nhds
      (htv.star.prodMk_nhds htg.star.neg)
  have ht : Tendsto (fun a => (a,g a)) (𝓝 (0:Z∞)) (𝓝 0) := by
    simpa [h0] using! (tendsto_id : Tendsto id (𝓝 (0:Z∞)) (𝓝 0)).prodMk_nhds
      ha.continuousAt.tendsto
  filter_upwards [he,ht.eventually (F.good_X J),htr.eventually (F.good_X J),htr.eventually hu]
    with a h h₁ h₂ h'
  intro hs
  have e := (F.residual_zero_iff J S J₀ S₀ hJ hS (a,g a) h₁).mp h
  have hr := h' ((F.residual_zero_iff J S J₀ S₀ hJ hS _ h₂).mpr
    (fun j => (F.F j).reflected (J₀ j) (S₀ j) (hJs j) (hSs j)
      (congrArg (fun z : Z∞ => z j) hs) (e j)))
  exact ⟨congrArg Prod.fst hr, neg_eq_iff_eq_neg.mp (congrArg Prod.snd hr), e⟩

end SynchronousBinary.Tsirelson.Response.Flow.Varying
