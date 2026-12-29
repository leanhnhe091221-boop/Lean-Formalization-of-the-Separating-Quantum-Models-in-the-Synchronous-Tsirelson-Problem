import SynchronousBinary.Tsirelson.ResponsePhysical

/-! Analytic critical points for physical perturbations in the exact sum
coordinates. Both the strength and the shape of the perturbation vary. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Filter Topology Matrix
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

omit [CompleteSpace P] [CompleteSpace W] in
theorem partial_gradient (B : W ≃L[ℝ] (W →L[ℝ] ℝ)) (f : P → W → ℝ)
    (c : P) (y : W) (ha : AnalyticAt ℝ (fun z : P × W => f z.1 z.2) (c,y)) :
    AnalyticAt ℝ (fun z : P × W => B.symm (fderiv ℝ (f z.1) z.2)) (c,y) := by
  let F := fun z : P × W => f z.1 z.2
  let J := ContinuousLinearMap.inr ℝ P W
  let T := (ContinuousLinearMap.compL ℝ W (P × W) ℝ).flip J
  have h : AnalyticAt ℝ (fun z => B.symm (T (fderiv ℝ F z))) (c,y) :=
    (B.symm.toContinuousLinearMap.analyticAt _).comp ((T.analyticAt _).comp ha.fderiv)
  apply h.congr
  filter_upwards [ha.eventually_analyticAt] with z hz
  have hd : HasFDerivAt (fun w => (z.1,w)) J z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id _)
  have he : HasFDerivAt (f z.1) (T (fderiv ℝ F z)) z.2 :=
    HasFDerivAt.comp (g := F) (g' := fderiv ℝ F z) z.2 hz.hasStrictFDerivAt.hasFDerivAt hd
  rw [he.fderiv]

/-- The root of x + tG(c,x) = 0 is analytic and locally unique. The
uniform linear bound comes from a single neighborhood of (c₀,0). -/
theorem stationary_root (G : P × W → W) (c : P) (ha : AnalyticAt ℝ G (c,0)) :
    ∃ a : ℝ × P → W, a (0,c) = 0 ∧ AnalyticAt ℝ a (0,c) ∧
      (∀ᶠ p in 𝓝 ((0:ℝ),c), a p = -(p.1 • G (p.2,a p)) ∧
        ‖a p‖ ≤ |p.1| * (‖G (c,0)‖ + 1)) ∧
      (∀ᶠ z in 𝓝 (((0:ℝ),c),(0:W)), z.2 = -(z.1.1 • G (z.1.2,z.2)) → z.2 = a z.1) := by
  let F := fun z : (ℝ × P) × W => z.2 + z.1.1 • G (z.1.2+c,z.2)
  have hF : AnalyticAt ℝ F 0 := by
    have hv : AnalyticAt ℝ (fun z : (ℝ × P) × W => z.2) 0 :=
      (ContinuousLinearMap.snd ℝ (ℝ × P) W).analyticAt 0
    have hp : AnalyticAt ℝ (fun z : (ℝ × P) × W => z.1.2) 0 :=
      ((ContinuousLinearMap.snd ℝ ℝ P).comp (ContinuousLinearMap.fst ℝ _ W)).analyticAt 0
    have hr : AnalyticAt ℝ (fun z : (ℝ × P) × W => z.1.1) 0 :=
      ((ContinuousLinearMap.fst ℝ ℝ P).comp (ContinuousLinearMap.fst ℝ _ W)).analyticAt 0
    have hg : AnalyticAt ℝ (fun z : (ℝ × P) × W => G (z.1.2+c,z.2)) 0 :=
      AnalyticAt.comp (g := G) (f := fun z : (ℝ × P) × W => (z.1.2+c,z.2))
        (by simpa using ha) ((hp.add analyticAt_const).prod hv)
    exact hv.add (hr.smul hg)
  have hd : ∀ w, fderiv ℝ F 0 (0,w) = w := by
    intro w
    let j := ContinuousLinearMap.inr ℝ (ℝ × P) W
    have hj : HasFDerivAt F (fderiv ℝ F 0) (j 0) := by
      rw [map_zero]
      exact hF.hasStrictFDerivAt.hasFDerivAt
    have he : F ∘ j = id := by funext w; simp [F,j]
    have hm := hj.comp (0:W) j.hasFDerivAt
    rw [he] at hm
    exact DFunLike.congr_fun (hm.unique (hasFDerivAt_id _)) w
  obtain ⟨g,hg,ha',_,hg',hu⟩ := implicit_zero F (ContinuousLinearEquiv.refl ℝ W)
    hF (by simp [F]) hd
  let j := fun p : ℝ × P => (p.1,p.2-c)
  let a := g ∘ j
  have hj : AnalyticAt ℝ j (0,c) := ((ContinuousLinearMap.fst ℝ ℝ P).analyticAt _).prod
    (((ContinuousLinearMap.snd ℝ ℝ P).analyticAt _).sub analyticAt_const)
  have h0 : j (0,c) = 0 := by simp [j]
  have ht : Tendsto j (𝓝 (0,c)) (𝓝 0) := h0 ▸ hj.continuousAt.tendsto
  have ha₀ : AnalyticAt ℝ a (0,c) :=
    AnalyticAt.comp (g := g) (f := j) (by rw [h0]; exact ha') hj
  have hz : a (0,c) = 0 := by simp [a,h0,hg]
  refine ⟨a,hz,ha₀,?_,?_⟩
  · have hg₀ : Tendsto (fun p => G (p.2,a p)) (𝓝 ((0:ℝ),c)) (𝓝 (G (c,0))) :=
      ha.continuousAt.tendsto.comp (((continuous_snd.tendsto _).prodMk_nhds
        (show Tendsto a (𝓝 (0,c)) (𝓝 0) from hz ▸ ha₀.continuousAt.tendsto)))
    filter_upwards [ht.eventually hg',hg₀.norm.eventually
        (gt_mem_nhds (lt_add_one _))] with p e h
    have eq : a p = -(p.1 • G (p.2,a p)) := by
      apply eq_neg_of_add_eq_zero_left
      simpa only [a,Function.comp_apply,F,j,sub_add_cancel] using! e
    refine ⟨eq,?_⟩
    conv_lhs => rw [eq,norm_neg,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h.le (abs_nonneg _)
  · have hj' : Tendsto (fun z : (ℝ × P) × W => (j z.1,z.2)) (𝓝 ((0,c),0)) (𝓝 0) :=
      (ht.comp (continuous_fst.tendsto _)).prodMk_nhds (continuous_snd.tendsto _)
    filter_upwards [hj'.eventually hu] with z h
    intro he
    apply h
    simp only [F,j,sub_add_cancel]
    exact eq_neg_iff_add_eq_zero.mp he


variable {d : ℕ}

theorem joint_anchor (f : P → V d → ℝ) (c : P)
    (ha : AnalyticAt ℝ (fun z : P × V d => f z.1 z.2) (c,0)) :
    ∃ a : ℝ × P → V d, a (0,c) = 0 ∧ AnalyticAt ℝ a (0,c) ∧
      ∀ᶠ p in 𝓝 ((0:ℝ),c), a p = -(p.1 • grad (f p.2) (a p)) := by
  obtain ⟨a,h0,ha',he,_⟩ := stationary_root
    (fun z => grad (f z.1) z.2) c (partial_gradient (dual d) f c 0 ha)
  exact ⟨a,h0,ha',he.mono fun _ h => h.1⟩

omit [CompleteSpace W] in
private theorem analytic_gradient (B : W ≃L[ℝ] (W →L[ℝ] ℝ)) {f : W → ℝ} {x : W}
    (ha : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun z => B.symm (fderiv ℝ f z)) x :=
  (B.symm.toContinuousLinearMap.analyticAt _).comp ha.fderiv

theorem analytic_grad {f : V d → ℝ} {x : V d} (ha : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (grad f) x :=
  analytic_gradient (dual d) ha

theorem anchor (f : V d → ℝ) (ha : AnalyticAt ℝ f 0) :
    ∃ a : ℝ → V d, a 0 = 0 ∧ AnalyticAt ℝ a 0 ∧
      ∀ᶠ ε in 𝓝 0, a ε = -(ε • grad f (a ε)) := by
  obtain ⟨a,h0,ha',he⟩ := joint_anchor (fun _ : ℝ => f) 0
    (AnalyticAt.comp (g := f) (f := fun z : ℝ × V d => z.2) ha
      ((ContinuousLinearMap.snd ℝ ℝ (V d)).analyticAt (0,0)))
  let j := ContinuousLinearMap.inl ℝ ℝ ℝ
  exact ⟨a ∘ j,h0,AnalyticAt.comp (g := a) (f := ⇑j) ha' (j.analyticAt _),
    (j.continuous.tendsto 0).eventually he⟩

theorem anchor_stationarity (f : V d → ℝ) (ε : ℝ) (x : V d)
    (he : x = -(ε • grad f x)) (v : V d) :
    trace (x.val * v.val) + ε * fderiv ℝ f x v = 0 := by
  rw [←dual_apply,show dual d x = -(ε • fderiv ℝ f x) from by
    conv_lhs => rw [he]
    rw [map_neg,map_smul,grad,ContinuousLinearEquiv.apply_symm_apply]]
  simp
end SynchronousBinary.Tsirelson.Response.Phys
