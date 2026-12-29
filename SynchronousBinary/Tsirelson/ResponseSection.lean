import Mathlib.Topology.Algebra.Module.Star
import SynchronousBinary.Tsirelson.ResponseGaugeIFT
import SynchronousBinary.Tsirelson.FlowSectionTransport

/-! Lemma 7.2, analytic section with exactly traceless displacement. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Frame
open Filter Topology Flow
local notation "I" => unitInterval
set_option maxHeartbeats 1400000
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [CompleteSpace A]
  [StarModule ℝ A] [ContinuousStar A]
variable (F : Frame A)

private theorem comp_zero {E B D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : E → B} {g : B → D} {a : E →L[ℝ] B} {b : B →L[ℝ] D}
    (hg : HasFDerivAt g b 0) (hf : HasFDerivAt f a 0) (h : f 0 = 0) :
    HasFDerivAt (g ∘ f) (b.comp a) 0 := by
  exact HasFDerivAt.comp 0 (by rw [h]; exact hg) hf


theorem gauge_endpoints :
    ∃ U Y : A → A, U 0 = 1 ∧ Y 0 = 0 ∧ AnalyticAt ℝ U 0 ∧ AnalyticAt ℝ Y 0 ∧
      (∀ x, F.E x = 0 → fderiv ℝ U 0 x = (1/2:ℝ) • F.C 0 x) ∧
      (∀ x, fderiv ℝ Y 0 x = x) ∧
      ∀ᶠ x in 𝓝 (0:A), F.E x = 0 → star x = x →
        star (U x) * U x = 1 ∧ U x * star (U x) = 1 ∧ star (Y x) = Y x ∧
        F.Good (Y x) ∧ U x * F.mu (Y x) * star (U x) = x := by
  letI : ContinuousStar C(I,A) :=
    ⟨((starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.compLeftContinuous ℝ I).continuous⟩
  obtain ⟨V,G,hv0,hg0,hv,hg,dv,dg,hs⟩ :=
    (frame F).solve_gauge (J A) (Flow.σ A) J_star σ_star (J_E F) (σ_E F)
  obtain ⟨u,hu0,hu,du,he⟩ := exists_solution A
  let c : A →L[ℝ] C(I,A) := ContinuousLinearMap.const ℝ I
  let e : C(I,A) →L[ℝ] A := ContinuousMap.evalCLM ℝ 1
  let U := e ∘ u ∘ G ∘ c
  let Y := e ∘ (fun a => a + J A (V a)) ∘ c
  have hGc : AnalyticAt ℝ (G ∘ c) 0 := AnalyticAt.comp (f := ⇑c)
    (g := G) (by rw [map_zero]; exact hg) (c.analyticAt _)
  have hG0 : (G ∘ c) 0 = 0 := by simp [hg0]
  have hU : AnalyticAt ℝ U 0 := (e.analyticAt _).comp (AnalyticAt.comp
    (g := u) (f := G ∘ c) (by rw [hG0]; exact hu) hGc)
  have hx : AnalyticAt ℝ (fun a => a + J A (V a)) 0 :=
    analyticAt_id.add (((J A).analyticAt _).comp hv)
  have hY : AnalyticAt ℝ Y 0 := (e.analyticAt _).comp (AnalyticAt.comp
    (g := fun a => a + J A (V a)) (f := ⇑c) (by rw [map_zero]; exact hx) (c.analyticAt _))
  refine ⟨U,Y,by simp [U,hg0,hu0,e],by simp [Y,hv0],hU,hY,?_,?_,?_⟩
  · intro x h
    have dc : HasFDerivAt (G ∘ c) ((fderiv ℝ G 0).comp c) 0 :=
      comp_zero hg.hasStrictFDerivAt.hasFDerivAt c.hasFDerivAt (map_zero _)
    have dU := e.hasFDerivAt.comp 0
      (comp_zero hu.hasStrictFDerivAt.hasFDerivAt dc hG0)
    have hE : (frame F).E (c x) = 0 := ContinuousMap.ext fun t => h
    have hc : (frame F).C 0 (c x) = c (F.C 0 x) := by
      apply ContinuousMap.ext
      intro t
      rw [C_apply F (frame F).good_zero (c x) t]
      rfl
    unfold U
    rw [dU.fderiv]
    simp only [ContinuousLinearMap.comp_apply,du,dg,P_def,hE,sub_zero,hc,map_smul]
    exact congrArg ((1/2:ℝ) • ·) (J_const_one _)
  · intro x
    have dd := (hasFDerivAt_id (𝕜 := ℝ) (0:C(I,A))).add
      ((J A).hasFDerivAt.comp 0 hv.hasStrictFDerivAt.hasFDerivAt)
    have dY := e.hasFDerivAt.comp 0 (comp_zero dd c.hasFDerivAt (map_zero _))
    unfold Y
    rw [show fderiv ℝ (e ∘ (fun a => a + J A (V a)) ∘ c) 0 = _ from dY.fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.id_apply,dv,map_zero,add_zero]
    rfl
  · have ht : Tendsto c (𝓝 (0:A)) (𝓝 0) := by simpa using c.continuous.tendsto 0
    have ht' : Tendsto (G ∘ c) (𝓝 0) (𝓝 0) := hG0 ▸ hGc.continuousAt.tendsto
    filter_upwards [ht.eventually hs,ht'.eventually he] with x h h'
    intro hx hsx
    obtain ⟨hstar,her,hgood,hgstar,hev,hG,hV⟩ :=
      h (ContinuousMap.ext fun _ => hsx) (ContinuousMap.ext fun _ => hx)
    obtain ⟨hi,hd,huni⟩ := h'
    let Z := c x + J A (V (c x))
    have hz : ∀ t ∈ Set.Ioo (0:ℝ) 1,
        HasDerivAt (extend Z) (extend (V (c x)) t) t := by
      intro t ht
      simpa only [zero_add] using!
        (hasDerivAt_const t x).add (hasDerivAt_J (V (c x)) t ht)
    have eq := Flow.complete_equation F hgood her hev hG
      ((frame F).rhsV (Flow.σ A) Z (V (c x)) (G (c x))) rfl hV
    have ht'' := transport_moment F (u (G (c x))) _ _ _ hd hgstar hz hi hgood eq
    exact ⟨ContinuousMap.ext_iff.mp (huni hgstar).1 1,
      ContinuousMap.ext_iff.mp (huni hgstar).2 1,ContinuousMap.ext_iff.mp hstar 1,
      good_apply F hgood 1,ht''.trans (by simp [Z,c])⟩


omit [CompleteSpace A] [ContinuousStar A] [StarModule ℝ A] in
theorem weighted_conjugation (u y : A) (hu : u * star u = 1) :
    (∑ i, F.w i • (u * F.block y i * star u)) =
    F.b • (1:A) + u * F.mu y * star u := by
  have he : F.mu y = (∑ i, F.w i • F.block y i) - F.b • (1:A) := by
    simp only [mu,smul_sub,Finset.sum_sub_distrib,F.base]
  rw [he,mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc,hu,Finset.mul_sum,
      Finset.sum_mul,add_sub_cancel]
  simp only [smul_mul_assoc,mul_smul_comm]

omit [CompleteSpace A] [ContinuousStar A] in
theorem block_symmetry {y : A} (hy : star y = y) (h : F.Good y) (i : Fin 4) :
    star (F.block y i) = F.block y i ∧ F.block y i * F.block y i = 1 := by
  refine ⟨by rw [star_block,hy],?_⟩
  rw [block,rotate_mul (h i),F.sq_s,rotate,mul_one,cay_inv (h i)]

omit [CompleteSpace A] [ContinuousStar A] [StarModule ℝ A] in
theorem unit_inverse {u : A} (h : star u * u = 1) (h' : u * star u = 1) :
    Ring.inverse u = star u := by
  have hu : IsUnit u := ⟨⟨u,star u,h',h⟩,rfl⟩
  exact hu.mul_right_cancel ((Ring.inverse_mul_cancel _ hu).trans h.symm)


omit [StarModule ℝ A] [ContinuousStar A] in
theorem section_derivative (i : Fin 4) (U Y : A → A)
    (hu : U 0 = 1) (hy : Y 0 = 0) (ha : AnalyticAt ℝ U 0) (hb : AnalyticAt ℝ Y 0)
    (hl : AnalyticAt ℝ (fun x => U x * F.block (Y x) i * Ring.inverse (U x)) 0)
    {x a : A} (du : fderiv ℝ U 0 x = a) (dy : fderiv ℝ Y 0 x = x) :
    fderiv ℝ (fun x => U x * F.block (Y x) i * Ring.inverse (U x)) 0 x =
      bracket (F.T i x + a) (F.s i) := by
  have hx : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa using! (hasDerivAt_id' (0:ℝ)).smul_const x
  have hu' := ha.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hx (by simp)
  have hy' := hb.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hx (by simp)
  rw [du] at hu'
  rw [dy] at hy'
  have hi : HasFDerivAt Ring.inverse
      (-(ContinuousLinearMap.mulLeftRight ℝ A 1 1)) (1:A) :=
    hasFDerivAt_ringInverse (1:Aˣ)
  have hd := hi.comp_hasDerivAt_of_eq _ hu' (by simp [hu])
  have ht := (F.T i).hasFDerivAt.comp_hasDerivAt _ hy'
  have hr := deriv_rotate ht (by simp [hy]) (F.s i)
  have e := hl.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hx (by simp)
  rw [e.unique ((hu'.mul hr).mul hd)]
  simp [hu,hy,bracket,ContinuousLinearMap.mulLeftRight_apply]
  noncomm_ring

/-- The exact local section and formula (7.2) for its first derivative. -/
theorem section_exists :
    ∃ L : Fin 4 → A → A, (∀ i, L i 0 = F.s i) ∧ (∀ i, AnalyticAt ℝ (L i) 0) ∧
      (∀ i x, F.E x = 0 →
        fderiv ℝ (L i) 0 x = bracket (F.T i x + (1/2:ℝ) • F.C 0 x) (F.s i)) ∧
      (∀ᶠ x in 𝓝 (0:A), F.E x = 0 → star x = x →
        (∀ i, star (L i x) = L i x ∧ L i x * L i x = 1) ∧
        ∑ i, F.w i • L i x = F.b • (1:A) + x) := by
  obtain ⟨U,Y,hu,hy,ha,hb,du,dy,he⟩ := F.gauge_endpoints
  let L := fun i x => U x * F.block (Y x) i * Ring.inverse (U x)
  have hl (i : Fin 4) : AnalyticAt ℝ (L i) 0 := by
    have hi : AnalyticAt ℝ Ring.inverse (U 0) := by
      rw [hu]
      exact analyticAt_inverse (1:Aˣ)
    have hs : AnalyticAt ℝ (fun x => F.block x i) (Y 0) := by
      rw [hy]
      exact F.analytic_block i
    exact (ha.mul (hs.comp hb)).mul (hi.comp ha)
  refine ⟨L,by intro i; simp [L,hu,hy],hl,
    fun i x hx => F.section_derivative i U Y hu hy ha hb (hl i) (du x hx) (dy x),?_⟩
  filter_upwards [he] with x h
  intro hx hs
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h hx hs
  simp only [L,unit_inverse h₁ h₂,F.weighted_conjugation _ _ h₂,h₅,and_true]
  intro i
  obtain ⟨hi,hi'⟩ := F.block_symmetry h₃ h₄ i
  constructor
  · simp [star_mul,hi,mul_assoc]
  · simp only [mul_assoc,show ∀ a : A, star (U x) * (U x * a) = a from
      fun a => by rw [←mul_assoc,h₁,one_mul]]
    rw [←mul_assoc (F.block (Y x) i),hi',one_mul,h₂]

end SynchronousBinary.Tsirelson.Response.Frame
