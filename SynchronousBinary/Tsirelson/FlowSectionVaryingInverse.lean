import SynchronousBinary.Tsirelson.FlowSectionVaryingMoment

/-! A simultaneous inverse chart for families of frames with varying weights.
The tangent projection and the inverse of the orbit differential are bounded
on the product. Their identities can be verified on each physical factor. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow.Varying
open Filter Topology
open scoped ENNReal
set_option maxHeartbeats 1300000
variable {ι : Type*} {A : ι → Type*}
  [∀ j, NormedRing (A j)] [∀ j, NormedAlgebra ℝ (A j)] [∀ j, StarRing (A j)]
  [∀ j, NormOneClass (A j)] [∀ j, NormedStarGroup (A j)] [∀ j, StarModule ℝ (A j)]
  (F : Varying A)
local notation "Z∞" => lp A ∞

def tangent (i : Fin 4) : Z∞ →L[ℝ] Z∞ :=
  (1/2:ℝ) • (Frame.herm -
    (ContinuousLinearMap.mulLeftRight ℝ (Z∞) (F.s i) (F.s i)).comp Frame.herm)
def proj (i : Fin 4) : (Fin 4 → Z∞) →L[ℝ] Z∞ :=
  (F.tangent i).comp (ContinuousLinearMap.proj i)
def coord : (Fin 4 → Z∞) →L[ℝ] Z∞ := ∑ i, (F.W i).comp (F.proj i)
def ad (i : Fin 4) : Z∞ →L[ℝ] Z∞ :=
  (ContinuousLinearMap.mul ℝ (Z∞)).flip (F.s i) - ContinuousLinearMap.mul ℝ (Z∞) (F.s i)
def correction : Z∞ →L[ℝ] Z∞ :=
  (1/2:ℝ) • ∑ i, (F.W i).comp ((F.U i).comp ((F.ad i).comp (F.T i)))
def right (i : Fin 4) : Z∞ →L[ℝ] Z∞ :=
  (F.ad i).comp (F.T i + F.correction)
def discrepancy (i : Fin 4) : (Fin 4 → Z∞) →L[ℝ] Z∞ :=
  F.proj i - (F.right i).comp F.coord
def orbit : (Fin 4 → Z∞) →L[ℝ] Z∞ :=
  -(∑ i, (F.W i).comp ((F.U i).comp (F.discrepancy i)))

theorem tangent_ev (i : Fin 4) (x : Z∞) (j : ι) :
    F.tangent i x j = (F.F j).tangent i (x j) := rfl

theorem proj_apply (i : Fin 4) (y : Fin 4 → Z∞) : F.proj i y = F.tangent i (y i) := rfl

theorem coord_ev (y : Fin 4 → Z∞) (j : ι) :
    F.coord y j = (F.F j).coord (fun i => y i j) := by
  simp only [coord, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    Family.sum_apply, W_apply, Frame.coord_apply,proj_apply,tangent_ev, Frame.proj_apply]

omit [∀ j, NormedStarGroup (A j)] [∀ j, StarModule ℝ (A j)] in
theorem correction_ev (x : Z∞) (j : ι) :
    F.correction x j = (F.F j).correction (x j) := by
  simp only [correction,_root_.smul_apply,_root_.sum_apply,
    ContinuousLinearMap.comp_apply,Frame.correction,lp.coeFn_smul, Pi.smul_apply,
    Family.sum_apply,W_apply,U_apply,Frame.ad_apply]
  rfl

omit [∀ j, NormedStarGroup (A j)] [∀ j, StarModule ℝ (A j)] in
theorem right_ev (i : Fin 4) (x : Z∞) (j : ι) :
    F.right i x j = (F.F j).right i (x j) := by
  change bracket ((F.F j).T i (x j) + F.correction x j) ((F.F j).s i) = _
  rw [F.correction_ev]
  rfl

omit [∀ j, NormedStarGroup (A j)] [∀ j, StarModule ℝ (A j)] in
theorem right_apply (i : Fin 4) (x : Z∞) :
    F.right i x = bracket (F.T i x + (1/2:ℝ) • F.C 0 x) (F.s i) := by
  apply lp.ext
  funext j
  rw [right_ev,Frame.right_apply]
  change _ = bracket ((F.F j).T i (x j) + (1/2:ℝ) • F.C 0 x j) ((F.F j).s i)
  rw [F.C_ev F.good_zero]
  rfl

theorem discrepancy_ev (i : Fin 4) (y : Fin 4 → Z∞) (j : ι) :
    F.discrepancy i y j = (F.F j).discrepancy i (fun k => y k j) := by
  change F.proj i y j - F.right i (F.coord y) j = _
  rw [right_ev,coord_ev]
  rfl

theorem orbit_ev (y : Fin 4 → Z∞) (j : ι) :
    F.orbit y j = (F.F j).orbit (fun i => y i j) := by
  simp only [orbit, _root_.neg_apply, _root_.sum_apply,
    ContinuousLinearMap.comp_apply, lp.coeFn_neg, Pi.neg_apply,Family.sum_apply,W_apply,
    U_apply,discrepancy_ev,Frame.orbit_apply]


theorem coord_star (y : Fin 4 → Z∞) : star (F.coord y) = F.coord y := by
  apply lp.ext
  funext j
  change star (F.coord y j) = F.coord y j
  rw [F.coord_ev,Frame.coord_star]

theorem E_coord (y : Fin 4 → Z∞) : F.E (F.coord y) = 0 := by
  apply lp.ext
  funext j
  rw [E_apply,F.coord_ev,Frame.E_coord]
  rfl

theorem orbit_skew (y : Fin 4 → Z∞) : star (F.orbit y) = -F.orbit y := by
  apply lp.ext
  funext j
  change star (F.orbit y j) = -F.orbit y j
  rw [F.orbit_ev,Frame.orbit_skew]

theorem orbit_decomposition (ho : ∀ j, (F.F j).OrbitExact) (y : Fin 4 → Z∞) (i : Fin 4) :
    bracket (F.orbit y) (F.s i) + F.right i (F.coord y) = F.proj i y := by
  apply lp.ext
  funext j
  change bracket (F.orbit y j) ((F.F j).s i) + F.right i (F.coord y) j =
    (F.F j).proj i (fun k => y k j)
  rw [F.orbit_ev,F.right_ev,F.coord_ev,Frame.orbit_decomposition _ (ho j)]

theorem tangent_idem (i : Fin 4) (x : Z∞) : F.tangent i (F.tangent i x) = F.tangent i x := by
  apply lp.ext
  funext j
  rw [F.tangent_ev,F.tangent_ev,Frame.tangent_idem]

theorem unique_symmetry (i : Fin 4) {y z : Z∞} (hy : star y = y) (hz : star z = z)
    (sy : y*y = 1) (sz : z*z = 1) (dy : ‖1-F.s i*y‖ < 1) (dz : ‖1-F.s i*z‖ < 1)
    (he : F.tangent i (y-z) = 0) : y = z := by
  apply lp.ext
  funext j
  exact (F.F j).unique_symmetry i (congrArg (fun x : Z∞ => x j) hy)
    (congrArg (fun x : Z∞ => x j) hz) (congrArg (fun x : Z∞ => x j) sy)
    (congrArg (fun x : Z∞ => x j) sz)
    ((lp.norm_apply_le_norm ENNReal.top_ne_zero (1-F.s i*y) j).trans_lt dy)
    ((lp.norm_apply_le_norm ENNReal.top_ne_zero (1-F.s i*z) j).trans_lt dz)
    (congrArg (fun x : Z∞ => x j) he)

omit [∀ j, NormedStarGroup (A j)] [∀ j, StarModule ℝ (A j)] in
theorem sq_s (i : Fin 4) : F.s i * F.s i = 1 :=
  lp.ext (funext fun j => (F.F j).sq_s i)

variable [∀ j, CompleteSpace (A j)] (L : Fin 4 → lp A ∞ → lp A ∞)

def tube (y : Fin 4 → Z∞) (i : Fin 4) :=
  rotate (F.orbit y) (L i (F.coord y)) - F.s i + (y i - F.proj i y)

omit [∀ j, CompleteSpace (A j)] in
theorem tube_zero (h0 : ∀ i, L i 0 = F.s i) : F.tube L 0 = 0 := by
  funext i
  simp [tube,h0]

theorem analytic_tube (ha : ∀ i, AnalyticAt ℝ (L i) 0) :
    AnalyticAt ℝ (F.tube L) 0 := by
  unfold tube
  apply AnalyticAt.pi
  intro i
  have hc : AnalyticAt ℝ (fun y => L i (F.coord y)) 0 :=
    AnalyticAt.comp (g := L i) (f := ⇑F.coord) (by rw [map_zero]; exact ha i)
      (F.coord.analyticAt _)
  have hr := analytic_rotate (F.orbit.analyticAt 0) (by simp) hc
  have hp : AnalyticAt ℝ (fun y : Fin 4 → Z∞ => y i) 0 :=
    (ContinuousLinearMap.proj i : (Fin 4 → Z∞) →L[ℝ] Z∞).analyticAt _
  exact (hr.sub analyticAt_const).add (hp.sub ((F.proj i).analyticAt _))

theorem deriv_tube (ho : ∀ j, (F.F j).OrbitExact)
    (h0 : ∀ i, L i 0 = F.s i) (ha : ∀ i, AnalyticAt ℝ (L i) 0)
    (hd : ∀ i x, F.E x = 0 →
      fderiv ℝ (L i) 0 x = bracket (F.T i x + (1/2:ℝ) • F.C 0 x) (F.s i)) :
    HasFDerivAt (F.tube L) (ContinuousLinearMap.id ℝ (Fin 4 → Z∞)) 0 := by
  have h := (F.analytic_tube L ha).hasStrictFDerivAt.hasFDerivAt
  suffices fderiv ℝ (F.tube L) 0 = ContinuousLinearMap.id ℝ (Fin 4 → Z∞) by rwa [this] at h
  apply ContinuousLinearMap.ext
  intro y
  have hy : HasDerivAt (fun t : ℝ => t • y) y 0 := by
    simpa using! (hasDerivAt_id' (0:ℝ)).smul_const y
  apply (h.comp_hasDerivAt_of_eq 0 hy (zero_smul ℝ y).symm).unique
  refine hasDerivAt_pi.mpr fun i => ?_
  have hc := F.coord.hasFDerivAt.comp_hasDerivAt 0 hy
  have hg := F.orbit.hasFDerivAt.comp_hasDerivAt 0 hy
  have hp := (F.proj i).hasFDerivAt.comp_hasDerivAt 0 hy
  have hx := (ha i).hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)
  have hg' := deriv_cay hg (by simp)
  have hg'' := deriv_cay hg.neg (by simp)
  have he := ((((hg'.fun_mul hx).fun_mul hg'').fun_sub (hasDerivAt_const 0 (F.s i))).fun_add
    (((hasDerivAt_pi.mp hy) i).fun_sub hp))
  convert! he using 1
  simp only [ContinuousLinearMap.id_apply,Function.comp_apply,Pi.neg_apply,zero_smul,map_zero,
    h0,cay_zero,neg_zero,resolv_zero,mul_one,one_mul,sub_zero,hd i _ (F.E_coord y),
    ←F.right_apply]
  have hd' := F.orbit_decomposition ho y i
  unfold bracket at hd'
  rw [mul_neg]
  rw [←hd']
  abel

theorem tube_inverse (ho : ∀ j, (F.F j).OrbitExact)
    (h0 : ∀ i, L i 0 = F.s i) (ha : ∀ i, AnalyticAt ℝ (L i) 0)
    (hd : ∀ i x, F.E x = 0 →
      fderiv ℝ (L i) 0 x = bracket (F.T i x + (1/2:ℝ) • F.C 0 x) (F.s i)) :
    ∃ f : (Fin 4 → Z∞) → Fin 4 → Z∞,
      Tendsto f (𝓝 F.s) (𝓝 0) ∧ ∀ᶠ Y in 𝓝 F.s, F.tube L (f Y) = Y - F.s := by
  obtain ⟨f,hf,hfa,_,_,hr⟩ := inverse_zero (F.tube L) (ContinuousLinearEquiv.refl ℝ _)
    (F.analytic_tube L ha) (F.tube_zero L h0) (F.deriv_tube L ho h0 ha hd)
  have ht : Tendsto (fun Y => Y - F.s) (𝓝 F.s) (𝓝 0) := by
    simpa using! (continuous_id.sub continuous_const : Continuous (fun Y => Y - F.s)).tendsto F.s
  exact ⟨fun Y => f (Y - F.s), hf ▸ hfa.continuousAt.tendsto.comp ht, ht.eventually hr⟩


/-- Nearby symmetry quadruples lie on the section up to a small simultaneous
unitary. This assertion applies to the same L as the forward section. -/
theorem chart (ho : ∀ j, (F.F j).OrbitExact) (L : Fin 4 → lp A ∞ → lp A ∞)
    (h0 : ∀ i, L i 0 = F.s i) (ha : ∀ i, AnalyticAt ℝ (L i) 0)
    (hd : ∀ i x, F.E x = 0 →
      fderiv ℝ (L i) 0 x = bracket (F.T i x + (1/2:ℝ) • F.C 0 x) (F.s i))
    (he : ∀ᶠ x in 𝓝 (0:Z∞), F.E x = 0 → star x = x →
      (∀ i, star (L i x) = L i x ∧ L i x * L i x = 1) ∧
      ∀ j, ∑ i, (F.F j).w i • L i x j = (F.F j).b • (1:A j) + x j) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Y in 𝓝 F.s, (∀ i, star (Y i) = Y i ∧ Y i * Y i = 1) →
      ∃ x u : Z∞, ‖x‖ < ε ∧ ‖u-1‖ < ε ∧ star x = x ∧ F.E x = 0 ∧
        star u * u = 1 ∧ u * star u = 1 ∧ ∀ i, Y i = u * L i x * star u := by
  intro ε hε
  obtain ⟨f,hf,hinv⟩ := F.tube_inverse L ho h0 ha hd
  have hx : Tendsto (F.coord ∘ f) (𝓝 F.s) (𝓝 0) := by
    simpa using (F.coord.continuous.tendsto _).comp hf
  have hg : Tendsto (F.orbit ∘ f) (𝓝 F.s) (𝓝 0) := by
    simpa using (F.orbit.continuous.tendsto _).comp hf
  have hu : Tendsto (fun Y => cay (F.orbit (f Y))) (𝓝 F.s) (𝓝 1) := by
    simpa using! (analytic_cay (analyticAt_id (𝕜 := ℝ)) (regular_zero (A := Z∞))).continuousAt.tendsto.comp hg
  have hu' : Tendsto (fun Y => cay (-F.orbit (f Y))) (𝓝 F.s) (𝓝 1) := by
    have ht : Tendsto (fun Y => -F.orbit (f Y)) (𝓝 F.s) (𝓝 0) := by simpa using! hg.neg
    simpa using! (analytic_cay (analyticAt_id (𝕜 := ℝ)) (regular_zero (A := Z∞))).continuousAt.tendsto.comp ht
  let Z := fun Y i => rotate (F.orbit (f Y)) (L i (F.coord (f Y)))
  have ht (i : Fin 4) : Tendsto (fun Y => Z Y i) (𝓝 F.s) (𝓝 (F.s i)) := by
    simpa [h0] using! (hu.mul ((ha i).continuousAt.tendsto.comp hx)).mul hu'
  have near (i : Fin 4) : ∀ᶠ y in 𝓝 (F.s i), ‖1-F.s i*y‖ < 1 := by
    have h : Continuous (fun y => ‖1-F.s i*y‖) := by fun_prop
    exact h.continuousAt.eventually (gt_mem_nhds (by simp [F.sq_s]))
  have hn : ∀ᶠ Y in 𝓝 F.s, ∀ i, ‖1-F.s i*Y i‖ < 1 ∧ ‖1-F.s i*Z Y i‖ < 1 := by
    refine eventually_all.mpr fun i => ?_
    exact (((continuous_apply i).tendsto F.s).eventually (near i)).and
      ((ht i).eventually (near i))
  filter_upwards [hinv,hx.eventually he,hg.eventually regular_nhds,hn,
    hx.norm.eventually (gt_mem_nhds (by simpa using hε)),
    (hu.sub_const 1).norm.eventually (gt_mem_nhds (by simpa using hε))]
    with Y hY hs hreg hnear boundX boundU
  intro hsym
  simp only [Function.comp_apply] at hs hreg
  have hstar : star (cay (F.orbit (f Y))) = cay (-F.orbit (f Y)) := by
    rw [star_cay,orbit_skew]
  refine ⟨F.coord (f Y),cay (F.orbit (f Y)),boundX,boundU,F.coord_star _,F.E_coord _,
    ?_,?_,?_⟩
  · rw [hstar]
    simpa using! cay_inv hreg.neg
  · rw [hstar]
    exact cay_inv hreg
  intro i
  rw [hstar]
  obtain ⟨hi,hi'⟩ := (hs (F.E_coord _) (F.coord_star _)).1 i
  have hz : star (Z Y i) = Z Y i := by
    unfold Z
    rw [star_rotate (F.orbit_skew _),hi]
  have hz' : Z Y i * Z Y i = 1 := by
    unfold Z
    rw [rotate_mul hreg,hi',rotate,mul_one,cay_inv hreg]
  apply F.unique_symmetry i (hsym i).1 hz (hsym i).2 hz' (hnear i).1 (hnear i).2
  have eq : Z Y i - F.s i + (f Y i - F.proj i (f Y)) = Y i - F.s i := congrFun hY i
  have h : Y i - Z Y i = f Y i - F.proj i (f Y) := by
    calc Y i - Z Y i = (Y i - F.s i) - (Z Y i - F.s i) := by abel
         _ = _ := by rw [←eq]; abel
  rw [h,map_sub,proj_apply,tangent_idem,sub_self]

end SynchronousBinary.Tsirelson.Response.Flow.Varying
