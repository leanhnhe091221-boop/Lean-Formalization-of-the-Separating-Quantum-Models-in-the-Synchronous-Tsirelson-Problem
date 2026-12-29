import SynchronousBinary.Tsirelson.FlowSectionVaryingTransport

/-! Simultaneous parallel transport and evaluation at time one. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow.Varying
open Filter Topology
open scoped ENNReal
set_option maxHeartbeats 1300000
variable {ι : Type*} {A : ι → Type*}
  [∀ j, NormedRing (A j)] [∀ j, NormedAlgebra ℝ (A j)] [∀ j, StarRing (A j)]
  [∀ j, NormOneClass (A j)]
  [∀ j, NormedStarGroup (A j)] [∀ j, StarModule ℝ (A j)] [∀ j, CompleteSpace (A j)]
  (F : Varying A)
local notation "Z∞" => lp A ∞

local notation "I" => unitInterval
local notation "PA" => (fun j => C(I,A j))
local notation "P∞" => lp PA ∞

private theorem comp_zero {E B D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : E → B} {g : B → D} {a : E →L[ℝ] B} {b : B →L[ℝ] D}
    (hg : HasFDerivAt g b 0) (hf : HasFDerivAt f a 0) (h : f 0 = 0) :
    HasFDerivAt (g ∘ f) (b.comp a) 0 := by
  exact HasFDerivAt.comp 0 (by rw [h]; exact hg) hf


theorem gauge_endpoints :
    ∃ U Y : Z∞ → Z∞, U 0 = 1 ∧ Y 0 = 0 ∧ AnalyticAt ℝ U 0 ∧ AnalyticAt ℝ Y 0 ∧
      (∀ x, F.E x = 0 → fderiv ℝ U 0 x = (1/2:ℝ) • F.C 0 x) ∧
      (∀ x, fderiv ℝ Y 0 x = x) ∧
      ∀ᶠ x in 𝓝 (0:Z∞), F.E x = 0 → star x = x →
        star (U x) * U x = 1 ∧ U x * star (U x) = 1 ∧ star (Y x) = Y x ∧
        F.Good (Y x) ∧ U x * F.mu (Y x) * star (U x) = x := by
  let c : Z∞ →L[ℝ] P∞ := constant
  let e : P∞ →L[ℝ] Z∞ := endpoint
  let jop : P∞ →L[ℝ] P∞ := integrate
  obtain ⟨V,G,hv0,hg0,hv,hg,dv,dg,hs⟩ := F.paths.solve jop time
    (fun j => J (A j)) (fun j => σ (A j)) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => J_star) (fun _ => σ_star)
  obtain ⟨u,hu0,hu,du,he,_⟩ := exists_volterra (A := P∞) jop
  let U := e ∘ u ∘ G ∘ c
  let Y := e ∘ (fun a => a + jop (V a)) ∘ c
  have hGc : AnalyticAt ℝ (G ∘ c) 0 := AnalyticAt.comp (f := ⇑c)
    (g := G) (by rw [map_zero]; exact hg) (c.analyticAt _)
  have hG0 : (G ∘ c) 0 = 0 := by simp [hg0]
  have hU : AnalyticAt ℝ U 0 := (e.analyticAt _).comp (AnalyticAt.comp
    (g := u) (f := G ∘ c) (by rw [hG0]; exact hu) hGc)
  have hx : AnalyticAt ℝ (fun a => a + jop (V a)) 0 :=
    analyticAt_id.add (((jop).analyticAt _).comp hv)
  have hY : AnalyticAt ℝ Y 0 := (e.analyticAt _).comp (AnalyticAt.comp
    (g := fun a => a + jop (V a)) (f := ⇑c) (by rw [map_zero]; exact hx) (c.analyticAt _))
  refine ⟨U,Y,by simp [U,hg0,hu0]; rfl,by simp [Y,hv0],hU,hY,?_,?_,?_⟩
  · intro x h
    have dc : HasFDerivAt (G ∘ c) ((fderiv ℝ G 0).comp c) 0 :=
      comp_zero hg.hasStrictFDerivAt.hasFDerivAt c.hasFDerivAt (map_zero _)
    have dU := e.hasFDerivAt.comp 0
      (comp_zero hu.hasStrictFDerivAt.hasFDerivAt dc hG0)
    have hE : F.paths.E (c x) = 0 := by
      apply lp.ext
      funext j
      apply ContinuousMap.ext
      intro t
      exact congrArg (fun z : Z∞ => z j) h
    have hP : F.paths.P (c x) = c x := by
      change c x - F.paths.E (c x) = _
      rw [hE, sub_zero]
    unfold U
    rw [dU.fderiv]
    simp only [ContinuousLinearMap.comp_apply,du,dg,hP,map_smul]
    exact congrArg ((1/2:ℝ) • ·) (F.integrate_C x)
  · intro x
    have dd := (hasFDerivAt_id (𝕜 := ℝ) (0:P∞)).add
      ((jop).hasFDerivAt.comp 0 hv.hasStrictFDerivAt.hasFDerivAt)
    have dY := e.hasFDerivAt.comp 0 (comp_zero dd c.hasFDerivAt (map_zero _))
    unfold Y
    rw [show fderiv ℝ (e ∘ (fun a => a + jop (V a)) ∘ c) 0 = _ from dY.fderiv]
    simp only [ContinuousLinearMap.comp_apply,add_apply,
      ContinuousLinearMap.id_apply,dv,map_zero,add_zero]
    rfl
  · have ht : Tendsto c (𝓝 (0:Z∞)) (𝓝 0) := by simpa using c.continuous.tendsto 0
    have ht' : Tendsto (G ∘ c) (𝓝 0) (𝓝 0) := hG0 ▸ hGc.continuousAt.tendsto
    have hunit : ∀ᶠ y in 𝓝 (0:P∞), IsUnit (u y) :=
      hu.continuousAt.tendsto.eventually
        (Units.isOpen.mem_nhds (show IsUnit (u 0) from hu0.symm ▸ isUnit_one))
    have hz : Tendsto (fun a => a + jop (V a)) (𝓝 0) (𝓝 0) := by
      simpa [hv0] using hx.continuousAt.tendsto
    have hty : Tendsto Y (𝓝 0) (𝓝 0) := by simpa [Y,hv0] using hY.continuousAt.tendsto
    filter_upwards [ht.eventually hs,ht'.eventually he,ht'.eventually hunit,
      ht.eventually (hz.eventually F.paths.good_nhds),hty.eventually F.good_nhds]
        with x h h' hu' hz' hy'
    intro hx hsx
    have hsc : star (c x) = c x := by
      apply lp.ext
      funext j
      apply ContinuousMap.ext
      intro t
      exact congrArg (fun z : Z∞ => z j) hsx
    obtain ⟨hv',hg',hr⟩ := h hsc
    have atj (j : ι) :
        star (U x j) * U x j = 1 ∧ U x j * star (U x j) = 1 ∧ star (Y x j) = Y x j ∧
          (F.F j).Good (Y x j) ∧ U x j * (F.F j).mu (Y x j) * star (U x j) = x j :=
      transport_component (F.F j) (x j) (V (c x) j) (G (c x) j) (u (G (c x)) j)
        (congrArg (fun z : Z∞ => z j) hx) (congrArg (fun z : Z∞ => z j) hsx)
        (congrArg (fun z : P∞ => z j) hv') (congrArg (fun z : P∞ => z j) hg')
        (hr j) (F.paths.good_ev hz' j) (unit_ev hu' j)
        (congrArg (fun z : P∞ => z j) h')
    refine ⟨lp.ext (funext fun j => (atj j).1),lp.ext (funext fun j => (atj j).2.1),
      lp.ext (funext fun j => (atj j).2.2.1),hy',?_⟩
    apply lp.ext
    funext j
    change U x j * F.mu (Y x) j * star (U x j) = _
    rw [mu_ev F hy']
    exact (atj j).2.2.2.2

end SynchronousBinary.Tsirelson.Response.Flow.Varying
