import SynchronousBinary.Tsirelson.ResponsePhaseMoving

/-! Formula (12.4) with prescribed real eigenvectors at the anchor. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Matrix Band Filter Topology
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {d : ℕ} {r : Fin 4 → ℝ} {ε β z : ℝ}

def gapCap (s : Fin d → ℝ) := 1 + ∑ i, ∑ j, |(s i - s j)⁻¹|

lemma gapCap_pos (s : Fin d → ℝ) : 0 < gapCap s := by unfold gapCap; positivity


lemma gapCap_near {s : Fin d → ℝ} (hi : Function.Injective s) :
    ∀ᶠ t in 𝓝 s, ∀ i j, i ≠ j → |(t i - t j)⁻¹| ≤ gapCap s := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · simp [h]
  have hc : ContinuousAt (fun t : Fin d → ℝ => |(t i - t j)⁻¹|) s :=
    (((continuous_apply i).continuousAt.sub (continuous_apply j).continuousAt).inv₀
      (sub_ne_zero.mpr (hi.ne h))).abs
  have hlt : |(s i - s j)⁻¹| < gapCap s := by
    have h₁ := Finset.single_le_sum (f := fun k => |(s i - s k)⁻¹|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h₂ := Finset.single_le_sum (f := fun k => ∑ l, |(s k - s l)⁻¹|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    unfold gapCap
    linarith
  exact (hc.eventually (gt_mem_nhds hlt)).mono fun _ hy _ => le_of_lt hy

lemma phaseGrid_ratio_near (α : ℝ) (hr : ∀ i, 0 < r i) (he : 0 < ε) (β μ : ℝ)
    (hc : ∀ κ : ℝ, 0 < κ → ∀ i j, AnalyticAt ℝ
      (fun δ => Threshold.coeff α r κ β (Threshold.scale r ε) δ i j) 0)
    {P : ℝ × Grid → Prop} (hp : ∀ᶠ b in 𝓝 ((0:ℝ),ε • perturbation α r ε,(0:ℝ),μ), P b) :
    ∀ᶠ κ in 𝓝[>] (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), P (δ/κ,phaseGrid α r ε β μ κ δ) := by
  have ht : Tendsto (fun κ => ((0:ℝ), ε • perturbation α r ε, κ, μ)) (𝓝[>] (0:ℝ))
      (𝓝 (0, ε • perturbation α r ε,0,μ)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)))
  filter_upwards [self_mem_nhdsWithin,ht.eventually hp.eventually_nhds] with κ hk hκ
  have h := (phaseGrid_analytic μ κ (hc κ hk)).continuousAt.tendsto
  rw [phaseGrid_zero α hr he] at h
  have hd : Tendsto (fun δ : ℝ => δ/κ) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.div_const κ).tendsto 0
  exact ((hd.prodMk_nhds h).eventually hκ).filter_mono nhdsWithin_le_nhds

theorem moving_eigenphase (α : ℝ) (hr : ∀ i, 0 < r i) (he : 0 < ε)
    (hb : β ∈ Set.Ioc (0:ℝ) (1/32)) (hz : 2 < z)
    (hc : ∀ κ : ℝ, 0 < κ → ∀ i j, AnalyticAt ℝ
      (fun δ => Threshold.coeff α r κ β (Threshold.scale r ε) δ i j) 0)
    (a : Grid → V d) (x : V d)
    (ha : ∀ᶠ μ in 𝓝 (1/2:ℝ),
      AnalyticAt ℝ a (ε • perturbation α r ε,0,μ) ∧ a (ε • perturbation α r ε,0,μ) = x)
    (s : Fin d → ℝ) (w : Family d) (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) 4)
    (hi : Function.Injective s) (ho : OrthoRows w)
    (heig : ∀ i, Eig (SmoothTrace.anchor z x) (s i) (w i)) (ρ : Fin d → ℝ)
    (P : ℝ → Grid → V d → (Fin d → ℝ) → Family d → Prop)
    (hp : ∀ᶠ μ in 𝓝 (1/2:ℝ), ∀ᶠ b in 𝓝 ((0:ℝ),(ε • perturbation α r ε,(0:ℝ),μ),x,s,w),
      P b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2) :
    ∃ μ ∈ Set.Icc (0:ℝ) 1, ∃ᶠ κ in 𝓝[>] (0:ℝ), 0 < κ ∧ 2 ≤ (z-1/2)/κ ∧
      ∃ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < κ^2 ∧
        let q := phaseGrid α r ε β μ κ δ
        ∃ (t : Fin d → ℝ) (v : Family d), Function.Injective t ∧ OrthoRows v ∧
          (∀ i, Eig (SmoothTrace.anchor z (a q)) (t i) (v i)) ∧
          (∀ i, t i ∈ Set.Icc (0:ℝ) 4) ∧
          (∀ i j, i ≠ j → |(t i - t j)⁻¹| ≤ gapCap s) ∧
          Threshold.PhaseClose z μ β κ δ t ρ ∧ P (δ/κ) q (a q) t v := by
  have hsym (y : V d) : (SmoothTrace.anchor z y).IsSymm :=
    isHermitian_iff_isSymm.mp <| isHermitian_iff_isSelfAdjoint.mpr
      (SmoothTrace.anchor_selfadjoint z y)
  obtain ⟨e,u,he₀,hu₀,hea,hua,hev⟩ := analytic_eigenbasis _ (hsym x) w s hi ho heig
  have he₁ (i) : e (SmoothTrace.anchor z x) i ≤ 4 := by rw [he₀]; exact (hs i).2.le
  have he₂ : Function.Injective (e (SmoothTrace.anchor z x)) := by rwa [he₀]
  obtain ⟨μ,hμ,⟨⟨han,hax⟩,hP⟩,hk⟩ :=
    moving_phase α hr he hb hz hc a x ha e hea he₁ he₂ ρ _ (ha.and hp)
  refine ⟨μ,hμ,?_⟩
  let p₀ : Grid := (ε • perturbation α r ε,0,μ)
  let X := fun p : Grid => SmoothTrace.anchor z (a p)
  have hX : Tendsto X (𝓝 p₀) (𝓝 (SmoothTrace.anchor z x)) := by
    have h₁ : AnalyticAt ℝ X p₀ :=
      AnalyticAt.comp (f := fun p => ((0:ℝ),a p)) (g := fun p : ℝ × V d => SmoothTrace.anchor z p.2)
        (SmoothTrace.anchor_analytic z ((0:ℝ),a p₀)) (analyticAt_const.prod han)
    have h₂ : X p₀ = SmoothTrace.anchor z x := congrArg (SmoothTrace.anchor z) hax
    exact h₂ ▸ h₁.continuousAt.tendsto
  have hA : Tendsto a (𝓝 p₀) (𝓝 x) := hax ▸ han.continuousAt.tendsto
  have hE : Tendsto (fun p => e (X p)) (𝓝 p₀) (𝓝 s) :=
    he₀ ▸ hea.continuousAt.tendsto.comp hX
  have hV : Tendsto (fun p => u (X p)) (𝓝 p₀) (𝓝 w) :=
    hu₀ ▸ hua.continuousAt.tendsto.comp hX
  have hrange : ∀ᶠ t in 𝓝 s, ∀ i, t i ∈ Set.Icc (0:ℝ) 4 := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).tendsto s).eventually
      (Icc_mem_nhds (hs i).1 (hs i).2)
  have hg : ∀ᶠ p in 𝓝 p₀, Function.Injective (e (X p)) ∧ OrthoRows (u (X p)) ∧
      (∀ i, Eig (X p) (e (X p) i) (u (X p) i)) ∧
      (∀ i, e (X p) i ∈ Set.Icc (0:ℝ) 4) ∧
      (∀ i j, i ≠ j → |(e (X p) i - e (X p) j)⁻¹| ≤ gapCap s) := by
    filter_upwards [hX.eventually hev,hE.eventually hrange,hE.eventually (gapCap_near hi)]
      with p hp₀ hp₁ hp₂
    exact ⟨(hp₀ (hsym _)).1,(hp₀ (hsym _)).2.1,(hp₀ (hsym _)).2.2,hp₁,hp₂⟩

  have ht : Tendsto (fun b : ℝ × Grid => (b.1,b.2,a b.2,e (X b.2),u (X b.2)))
      (𝓝 ((0:ℝ),p₀)) (𝓝 (0,p₀,x,s,w)) :=
    (continuous_fst.tendsto _).prodMk_nhds ((continuous_snd.tendsto _).prodMk_nhds
      ((hA.comp (continuous_snd.tendsto _)).prodMk_nhds ((hE.comp (continuous_snd.tendsto _)).prodMk_nhds (hV.comp (continuous_snd.tendsto _)))))
  have h₁ := phaseGrid_near α hr he β μ hc hg
  have h₂ := phaseGrid_ratio_near α hr he β μ hc (ht.eventually hP)
  have h₃ : ∀ᶠ κ in 𝓝[>] (0:ℝ), 0 < κ ∧ 2 ≤ (z-1/2)/κ := by
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (show (0:ℝ) < (z-1/2)/2 by linarith) : ∀ᶠ κ in 𝓝 (0:ℝ), κ < (z-1/2)/2).filter_mono
        nhdsWithin_le_nhds] with κ hk₀ hκ
    exact ⟨hk₀,(le_div_iff₀ hk₀).mpr (by linarith)⟩
  apply (hk.and_eventually (h₃.and (h₁.and h₂))).mono
  rintro κ ⟨hk',⟨hk₁,hk₂⟩,hg',hp'⟩
  refine ⟨hk₁,hk₂,?_⟩
  have hd : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < κ^2 :=
    (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
      ((show ∀ᶠ δ in 𝓝 (0:ℝ), δ < κ^2 from gt_mem_nhds (sq_pos_of_pos hk₁)).filter_mono
        nhdsWithin_le_nhds)
  apply (hk'.and_eventually (hd.and (hg'.and hp'))).mono
  rintro δ ⟨hphase,⟨hd₁,hd₂⟩,⟨ht₁,ht₂,ht₃,ht₄,ht₅⟩,hpf⟩
  let q := phaseGrid α r ε β μ κ δ
  exact ⟨hd₁,hd₂,e (X q),u (X q),ht₁,ht₂,ht₃,ht₄,ht₅,hphase,hpf⟩

end SynchronousBinary.Tsirelson.Response.Phys
