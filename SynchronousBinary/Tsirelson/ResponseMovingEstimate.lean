import SynchronousBinary.Tsirelson.ResponseMoving
import SynchronousBinary.Tsirelson.ResponseContinuity
import SynchronousBinary.Tsirelson.CornerPhaseAnchor

/-! Quantitative nondegeneracy of the moving critical point in §12.1.
In symmetry coordinates the nonconstant part of the smooth objective
is multiplied by four, so its unperturbed Hessian is the identity. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Band Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {d n : ℕ} {z μ β : ℝ}

def gridEnergy (L : Fin 4 → V d → Mat d) (z β : ℝ) (p : Grid) (x : V d) : ℝ :=
  (1/2:ℝ) * dual d x x + score p.1 L x -
    4*p.2.1 * trace (cfc (SmoothTrace.primitive p.2.2 β) (SmoothTrace.anchor z x))

private theorem gradient_identity (L : Fin 4 → V d → Mat d) (p : Grid) (x : V d)
    (hs : DifferentiableAt ℝ (score p.1 L) x)
    (ha : DifferentiableAt ℝ (fun y : V d =>
      trace (cfc (SmoothTrace.primitive p.2.2 β) (SmoothTrace.anchor z y))) x)
    (hd : ∀ v : V d, fderiv ℝ (fun y : V d =>
      trace (cfc (SmoothTrace.primitive p.2.2 β) (SmoothTrace.anchor z y))) x v =
        (1/2:ℝ) * trace (spectralGradient z β p.2.2 x * v.val)) :
    grad (gridEnergy L z β p) x = equation L z β (p,x) := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) x
  have hq := ((dual d).toContinuousLinearMap.hasFDerivAt.clm_apply hi).const_mul (1/2:ℝ)
  have hh := (hq.add hs.hasFDerivAt).sub (ha.hasFDerivAt.const_mul (4*p.2.1))
  apply (dual d).injective
  rw [equation,grad,ContinuousLinearEquiv.apply_symm_apply,map_add,map_add,map_smul,
    grad,ContinuousLinearEquiv.apply_symm_apply]
  have he : fderiv ℝ (gridEnergy L z β p) x = _ := hh.fderiv
  rw [he]
  ext v
  change (1/2:ℝ) * (dual d x v + dual d v x) + fderiv ℝ (score p.1 L) x v -
    4*p.2.1 * (fderiv ℝ (fun y : V d =>
      trace (cfc (SmoothTrace.primitive p.2.2 β) (SmoothTrace.anchor z y))) x v) =
    dual d x v + fderiv ℝ (score p.1 L) x v +
    2 * dual d (project d ((-p.2.1) • spectralGradient z β p.2.2 x)) v
  rw [dual_swap v x,hd,project_pair,smul_mul_assoc,trace_smul,smul_eq_mul]
  ring

variable {L : Fin 4 → V (2*n+1) → Mat (2*n+1)}
theorem Section.gradient_grid (h : Section n L) (hm : μ ∈ Set.Icc (0:ℝ) 1)
    (hb : β ∈ Set.Ioc (0:ℝ) (1/32)) (hz : z ∈ SmoothTrace.Interval) :
    ∀ᶠ q : Grid × V (2*n+1) in 𝓝 ((0,0,μ),0),
      grad (gridEnergy L z β q.1) q.2 = equation L z β q := by
  have ht : Tendsto (fun q : Grid × V (2*n+1) => (q.1.1,q.2))
      (𝓝 ((0,0,μ),0)) (𝓝 (0,0)) := (continuous_fst.fst.prodMk continuous_snd).tendsto _
  have hu : Tendsto (fun q : Grid × V (2*n+1) => (q.1.2.2,q.2))
      (𝓝 ((0,0,μ),0)) (𝓝 (μ,0)) := (continuous_fst.snd.snd.prodMk continuous_snd).tendsto _
  filter_upwards [ht.eventually (h.joint_score 0).eventually_analyticAt,
    hu.eventually (SmoothTrace.anchor_trace _ hm hb hz).eventually_analyticAt,
    hu.eventually (SmoothTrace.anchor_deriv _ hm hb hz)] with q hs ha hd
  refine gradient_identity L q.1 q.2 ?_ ?_ hd
  · exact hs.differentiableAt.comp q.2
      (show DifferentiableAt ℝ (fun y : V (2*n+1) => (q.1.1,y)) q.2 by fun_prop)
  · exact ha.differentiableAt.comp q.2
      (show DifferentiableAt ℝ (fun y : V (2*n+1) => (q.1.2.2,y)) q.2 by fun_prop)

theorem dual_norm_sq (x : V d) : dual d x x = ‖x‖^2 := by
  rw [dual_apply]
  change trace (x.val * x.val) = ‖x.val‖^2
  rw [frobenius_norm_def,←Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  have hx (i j) : x.val j i = x.val i j := congrArg (fun a : Mat d => a i j) (symm x)
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hx i j,Real.rpow_two,Real.norm_eq_abs,sq_abs,sq]

private theorem positive_close (H : V d →L[ℝ] V d) (hh : ‖H-1‖ ≤ 1/2)
    (x : V d) : ‖x‖^2/2 ≤ dual d (H x) x := by
  let y := H x - x
  have hy : ‖y‖ ≤ 1/2*‖x‖ :=
    ((H-1).le_of_opNorm_le hh x)
  have hn : ‖y‖^2 ≤ (1/2*‖x‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hy _
  have hp : 0 ≤ dual d (x + (2:ℝ) • y) (x + (2:ℝ) • y) := by
    rw [dual_norm_sq]
    positivity
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,
    smul_eq_mul,dual_swap x y,dual_norm_sq] at hp
  rw [show H x = y + x from (sub_add_cancel _ _).symm,map_add,
    _root_.add_apply,dual_norm_sq]
  linarith only [hn,hp]

private theorem regular_differential {P W : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (g : P → W → W) (p : P) (ha : AnalyticAt ℝ (fun q : P × W => g q.1 q.2) (p,0))
    (he : g p =ᶠ[𝓝 0] id) :
    ∀ᶠ q : P × W in 𝓝 (p,0),
      let H := fderiv ℝ (g q.1) q.2
      IsUnit H ∧ ‖H-1‖ ≤ 1/2 ∧ ‖Ring.inverse H‖ ≤ ‖(1 : W →L[ℝ] W)‖ + 1 := by
  let G := fun q : P × W => g q.1 q.2
  let J := ContinuousLinearMap.inr ℝ P W
  let T := (ContinuousLinearMap.compL ℝ W (P × W) W).flip J
  have ht : AnalyticAt ℝ (fun q => T (fderiv ℝ G q)) (p,0) :=
    (T.analyticAt _).comp ha.fderiv
  have h' : AnalyticAt ℝ (fun q : P × W => fderiv ℝ (g q.1) q.2) (p,0) := by
    apply ht.congr
    filter_upwards [ha.eventually_analyticAt] with q hq
    have hd : HasFDerivAt (fun w => (q.1,w)) J q.2 :=
      (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id _)
    have hh : HasFDerivAt (g q.1) (T (fderiv ℝ G q)) q.2 :=
      (show HasFDerivAt G (fderiv ℝ G q) (q.1,q.2) from hq.hasStrictFDerivAt.hasFDerivAt).comp q.2 hd
    exact hh.fderiv.symm
  have h₀ : fderiv ℝ (g p) 0 = 1 := by rw [he.fderiv_eq,(hasFDerivAt_id _).fderiv]; rfl
  have hs : Tendsto (fun q : P × W => fderiv ℝ (g q.1) q.2) (𝓝 (p,0)) (𝓝 1) := by
    simpa only [h₀] using! h'.continuousAt.tendsto
  have hh : Tendsto (fun q : P × W => ‖fderiv ℝ (g q.1) q.2-1‖) (𝓝 (p,0)) (𝓝 0) := by
    simpa using! (hs.sub_const 1).norm
  have hi : Tendsto (fun q : P × W => ‖Ring.inverse (fderiv ℝ (g q.1) q.2)‖)
      (𝓝 (p,0)) (𝓝 ‖(1 : W →L[ℝ] W)‖) := by
    simpa using! ((inverse_continuous isUnit_one).tendsto.comp hs).norm
  exact (hs.eventually (Units.isOpen.mem_nhds isUnit_one)).and
    ((hh.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))).and
      (hi.eventually (ge_mem_nhds (lt_add_one _))))

theorem Section.regular_grid (h : Section n L) (hm : μ ∈ Set.Icc (0:ℝ) 1)
    (hb : β ∈ Set.Ioc (0:ℝ) (1/32)) (hz : z ∈ SmoothTrace.Interval) :
    ∀ᶠ q : Grid × V (2*n+1) in 𝓝 ((0,0,μ),0),
      let H := hess (gridEnergy L z β q.1) q.2
      IsUnit H ∧ ‖Ring.inverse H‖ ≤ ‖(1 : V (2*n+1) →L[ℝ] V (2*n+1))‖ + 1 ∧
        ∀ v, ‖v‖^2/2 ≤ dual (2*n+1) (H v) v := by
  let g := fun p => grad (gridEnergy L z β p)
  have hg : AnalyticAt ℝ (fun q : Grid × V (2*n+1) => g q.1 q.2) ((0,0,μ),0) :=
    (h.equation_analytic hm hb hz).congr (Filter.EventuallyEq.symm (h.gradient_grid hm hb hz))
  have he : g (0,0,μ) =ᶠ[𝓝 0] id := by
    have ht : Tendsto (fun x : V (2*n+1) => (((0,0,μ):Grid),x)) (𝓝 0) (𝓝 ((0,0,μ),0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually (h.gradient_grid hm hb hz)] with x hx
    exact hx.trans (zero_equation L x)
  filter_upwards [regular_differential g _ hg he] with q hr
  exact ⟨hr.1,hr.2.2,positive_close _ hr.2.1⟩

/-- The branch selected by the implicit equation is the locally unique
critical point of the smooth score on the transversal, and its Hessian
has a uniform lower bound. -/
theorem Section.critical_grid (h : Section n L) (hm : μ ∈ Set.Icc (0:ℝ) 1)
    (hb : β ∈ Set.Ioc (0:ℝ) (1/32)) (hz : z ∈ SmoothTrace.Interval) :
    ∃ a : Grid → V (2*n+1), a (0,0,μ) = 0 ∧ AnalyticAt ℝ a (0,0,μ) ∧
      (∀ᶠ p in 𝓝 (0,0,μ),
        grad (gridEnergy L z β p) (a p) = 0 ∧
        ∀ v, ‖v‖^2/2 ≤ dual (2*n+1) (hess (gridEnergy L z β p) (a p) v) v) ∧
      (∀ᶠ q in 𝓝 ((0,0,μ),0), grad (gridEnergy L z β q.1) q.2 = 0 ↔ q.2 = a q.1) := by
  obtain ⟨a,h0,ha,he,hu⟩ := h.branch hm hb hz
  have ht : Tendsto (fun p => (p,a p)) (𝓝 (0,0,μ)) (𝓝 ((0,0,μ),0)) :=
    tendsto_id.prodMk_nhds (h0 ▸ ha.continuousAt.tendsto)
  have h' := h.gradient_grid hm hb hz
  have hc : ∀ᶠ p in 𝓝 (0,0,μ), grad (gridEnergy L z β p) (a p) = 0 := by
    filter_upwards [ht.eventually h',he] with p hq hp
    exact hq.trans hp
  refine ⟨a,h0,ha,?_,?_⟩
  · filter_upwards [hc,ht.eventually (h.regular_grid hm hb hz)] with p hp hr
    exact ⟨hp,hr.2.2⟩
  · filter_upwards [h',hu,(continuous_fst.tendsto (((0,0,μ):Grid), (0:V (2*n+1)))).eventually hc]
      with q hq hq' hp
    exact ⟨fun h₁ => hq' (hq.symm.trans h₁),fun h₂ => by rw [h₂]; exact hp⟩


/-- Physical displacement is first order in the coefficients and κ,
uniformly under a change of the phase center μ in a neighborhood. -/
theorem Section.displacement_grid (h : Section n L) (hm : μ ∈ Set.Icc (0:ℝ) 1)
    (hb : β ∈ Set.Ioc (0:ℝ) (1/32)) (hz : z ∈ SmoothTrace.Interval) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : Grid × V (2*n+1) in 𝓝 ((0,0,μ),0),
      equation L z β q = 0 → ∀ i,
      ‖projection L q.2 i - projection L 0 i‖ ≤ C * max ‖q.1.1‖ |q.1.2.1| := by
  obtain ⟨a,h0,ha,_,hu⟩ := h.branch hm hb hz
  let b : Grid → Grid := fun p => (0,0,p.2.2)
  have ht : Tendsto b (𝓝 (0,0,μ)) (𝓝 (0,0,μ)) :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_snd.snd)).tendsto _
  have he : ∀ᶠ p in 𝓝 (0,0,μ), a (b p) = 0 := by
    filter_upwards [(ht.prodMk_nhds tendsto_const_nhds).eventually hu] with p hp
    exact (hp (zero_equation L 0)).symm
  let R := fun i p => projection L (a p) i
  have hr (i) : AnalyticAt ℝ (R i) (0,0,μ) := by
    have ha' := AnalyticAt.comp (f := a) (g := L i) (by rw [h0]; exact h.ha i) ha
    exact (analyticAt_const (v := (1/2:ℝ))).smul
      ((analyticAt_const (v := (1 : Mat (2*n+1)))).add ha')
  choose C s hs hc using fun i => (hr i).hasStrictFDerivAt.exists_lipschitzOnWith
  have hi : ∀ᶠ p in 𝓝 (0,0,μ), ∀ i, p ∈ s i := eventually_all.mpr hs
  let K := ∑ i, (C i : ℝ)
  have hC (i) : (C i : ℝ) ≤ K :=
    Finset.single_le_sum (fun i _ => (C i).coe_nonneg) (Finset.mem_univ _)
  have hf := continuous_fst.tendsto (((0,0,μ):Grid), (0:V (2*n+1)))
  refine ⟨K,(C 0).coe_nonneg.trans (hC 0),?_⟩
  filter_upwards [hu,hf.eventually hi,hf.eventually (ht.eventually hi),hf.eventually he]
    with q hq h₁ h₂ hz'
  intro hq' i
  have hle := ((hc i).dist_le_mul q.1 (h₁ i) (b q.1) (h₂ i)).trans
    (mul_le_mul_of_nonneg_right (hC i) dist_nonneg)
  have hd : dist q.1 (b q.1) = max ‖q.1.1‖ |q.1.2.1| := by
    rw [Prod.dist_eq,dist_zero_right,dist_prod_same_right,dist_zero_right,Real.norm_eq_abs]
  unfold R at hle
  rw [hd,hz',←hq hq',dist_eq_norm] at hle
  exact hle

end SynchronousBinary.Tsirelson.Response.Phys
