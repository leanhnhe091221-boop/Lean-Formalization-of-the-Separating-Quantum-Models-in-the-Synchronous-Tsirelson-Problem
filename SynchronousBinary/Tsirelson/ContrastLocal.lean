import SynchronousBinary.Tsirelson.ContrastPhase
import SynchronousBinary.Tsirelson.ResponseContinuity

/-! The §12 transfer from local estimates. Stationarity in the original
small parameter agrees exactly with the zero-grid stationarity equation.
Uniqueness on the analytic branch fixes the prescribed anchor. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Band Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem moving_of_local (h : LocalComparisons) :
    ∀ (n : ℕ), 1 ≤ n → ∀ L, Section n L →
    ∀ (α : ℝ) (r : Fin 4 → ℝ), (∀ i, 0 < r i) → r 0 ≠ r 1 →
    ∀ᶠ p in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 (0 : V (2*n+1)),
      p.2 = -(p.1 • grad (score (perturbation α r p.1) L) p.2) →
      ∀ (v : Family (2*n+1)) (s : Fin (2*n+1) → ℝ), (∀ i, s i ∈ Set.Ioo (0:ℝ) 4) →
      Function.Injective s → ∀ hv : OrthoRows v,
      (∀ i, Eig (SmoothTrace.anchor (level n) p.2) (s i) (v i)) →
      Moving α r p.1 (Nat.succ_pos _) (response
        (1 + p.1 • hess (score (perturbation α r p.1) L) p.2) (eigVec v hv)) := by
  intro n hn L hL α r hp hr
  let β : ℝ := 1/32
  have hb : β ∈ Set.Ioc (0:ℝ) (1/32) := ⟨by norm_num [β], le_rfl⟩
  obtain ⟨a,ha₀,ha,he,hu⟩ := hL.branch (μ := 1/2)
    (show (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 by norm_num) hb
    (z := level n) (GlobalCritical.anchor_interval n)
  obtain ⟨c,hc,hctrl⟩ := GlobalCritical.controlled_phase hL hb
  have ha' : Tendsto a (𝓝 (0,0,1/2)) (𝓝 0) := ha₀ ▸ ha.continuousAt.tendsto
  have hg : ∀ᶠ p in 𝓝 (0,0,1/2), GoodPoint L β c a p := by
    filter_upwards [he,(tendsto_id.prodMk_nhds ha').eventually hctrl] with p hs h'
    exact ⟨hs, fun α r ε μ κ δ U h₁ h₂ h₃ h₄ h₅ h₆ => h' α r ε μ κ δ U h₁ h₂ h₃ h₄ h₅ h₆ hs⟩
  let C := fun ε : ℝ => ε • perturbation α r ε
  have ht : Tendsto C (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using! (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).smul
      (perturbation_continuous α hr).tendsto
  let f := fun p : ℝ × V (2*n+1) => (C p.1,p.2)
  let g := fun p : Edges × V (2*n+1) => ((p.1,(0:ℝ),(1/2:ℝ)),p.2)
  have hf : Tendsto f ((𝓝[>] 0) ×ˢ 𝓝 0) (𝓝 (0,0)) :=
    (ht.comp tendsto_fst).prodMk_nhds tendsto_snd
  have hg' : Tendsto g (𝓝 (0,0)) (𝓝 ((0,0,1/2),0)) :=
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).tendsto ((0:Edges),(0:V (2*n+1)))
  have hs := hg.and ha.eventually_analyticAt
  have ht' := ((continuous_fst.tendsto _).comp (hg'.comp hf)).eventually hs.eventually_nhds
  have hcf := (Threshold.scale_tendsto hp).eventually (Threshold.uniform_coefficients α hp hr)
  filter_upwards [hf.eventually (h n hn L hL β hb),(hg'.comp hf).eventually hu.eventually_nhds,
    ht',hcf.prod_inl (𝓝 (0:V (2*n+1))),
    (show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).prod_inl (𝓝 (0:V (2*n+1)))]
    with p hlocal huniq hs' hcoeff hpos
  intro hstat w s hsi hi ho heig
  have hstat' : p.2 + grad (score (C p.1) L) p.2 = 0 := by
    simp only [C,score_smul,grad_smul,Pi.smul_apply]
    exact eq_neg_iff_add_eq_zero.mp hstat
  have hsym : ∀ i j, C p.1 i j = C p.1 j i := by
    intro i j
    simp only [C,Pi.smul_apply,perturbation,Threshold.interaction,smul_eq_mul]
    ring
  have hμ : Tendsto (fun μ : ℝ => (C p.1,(0:ℝ),μ)) (𝓝 (1/2:ℝ))
      (𝓝 (C p.1,0,(1/2:ℝ))) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have hq : Tendsto (fun μ : ℝ => ((C p.1,(0:ℝ),μ),p.2)) (𝓝 (1/2:ℝ))
      (𝓝 ((C p.1,0,(1/2:ℝ)),p.2)) := hμ.prodMk_nhds tendsto_const_nhds
  have hnear : ∀ᶠ μ in 𝓝 (1/2:ℝ), AnalyticAt ℝ a (C p.1,0,μ) ∧ a (C p.1,0,μ) = p.2 := by
    filter_upwards [hμ.eventually hs',hq.eventually huniq] with μ h' h''
    refine ⟨h'.2,Eq.symm (h'' ?_)⟩
    simpa only [equation,neg_zero,zero_smul,map_zero,smul_zero,add_zero] using! hstat'
  rw [← (show hess (score (C p.1) L) p.2 =
      p.1 • hess (score (perturbation α r p.1) L) p.2 by
    simp only [C,score_smul,hess_smul,Pi.smul_apply])]
  exact select_moving α hp hpos hb (fun κ _ => (hcoeff κ β).1) a p.2 hnear
    (hs'.mono fun _ h' => h'.1) s w hsi hi ho heig
    (hlocal hsym hstat' c hc w ho s hi heig)

theorem anchors_of_local (phys : Threshold.Physical.PhysicalInputFive)
    (h : LocalComparisons) : AnchorTransfers :=
  anchors_of_moving phys (moving_of_local h)

end SynchronousBinary.Tsirelson.Response.Phys

