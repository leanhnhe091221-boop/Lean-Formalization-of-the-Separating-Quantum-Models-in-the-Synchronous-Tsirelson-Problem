import SynchronousBinary.Tsirelson.BandPolar

/-! Passage to a spectral basis for a possibly repeated spectrum. Compactness
lets us freeze all labels before selecting the central and distant rows. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology Matrix

variable {d n : ℕ} {F : Predicate}

theorem OrthoRows.eig_limit
    (K : Mat d) (v : Family d) (S : ℕ → Mat d) (w : ℕ → Family d) (e : ℕ → Fin d → ℝ)
    (hS : ∀ i j, Tendsto (fun a => S a i j) atTop (𝓝 (K i j)))
    (hw : Tendsto w atTop (𝓝 v)) (ho : ∀ a, OrthoRows (w a))
    (he : ∀ a i, Eig (S a) (e a i) (w a i)) :
    OrthoRows v ∧ ∃ r : Fin d → ℝ, ∀ i, Eig K (r i) (v i) := by
  have h (i j) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hw i) j
  have hv : OrthoRows v := by
    intro i j
    exact tendsto_nhds_unique (tendsto_finsetSum _ fun k _ => (h i k).mul (h j k))
      (tendsto_const_nhds.congr' (.of_forall fun a => (ho a i j).symm))
  refine ⟨hv,?_⟩
  let r (i : Fin d) := ∑ j, (∑ k, K j k * v i k) * v i j
  have hb (i j) := tendsto_finsetSum Finset.univ fun k _ => (hS j k).mul (h i k)
  have hE (i) : Tendsto (fun a => e a i) atTop (𝓝 (r i)) := by
    refine (tendsto_finsetSum _ fun j _ => (hb i j).mul (h i j)).congr' ?_
    filter_upwards with a
    simp only [he a i _,mul_assoc,← Finset.mul_sum,← sq,(ho a).unit,mul_one]
  refine ⟨r,fun i j => ?_⟩
  exact tendsto_nhds_unique (hb i j)
    (((hE i).mul (h i j)).congr' (.of_forall fun a => (he a i j).symm))

theorem Param.line_perturb (z : Param) (n : ℕ) (hz : z.r₁ ≠ z.r₂) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
      ∀ a, (z.line (t a)).r₁ ≠ (z.line (t a)).r₂ ∧ disc ((z.line (t a)).K n) ≠ 0 ∧
        0 < t a ∧ t a < 1 := by
  let s (a : ℕ) : ℝ := 1/(a+1:ℝ)
  have h : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h' : Tendsto s atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,.of_forall (fun a => by
      change s a ≠ 0; unfold s; positivity)⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((h'.eventually (z.generic_line n)).and
    (h.eventually (gt_mem_nhds (zero_lt_one' ℝ))))
  have hM : StrictMono (fun a => N+a) := fun _ _ h => Nat.add_lt_add_left h _
  refine ⟨fun a => s (N+a),h.comp hM.tendsto_atTop,fun a => ?_⟩
  obtain ⟨hd,hg⟩ := hN (N+a) (Nat.le_add_right N a)
  refine ⟨?_,hd,by unfold s; positivity,hg⟩
  simp only [line,ne_eq,add_left_inj]
  exact fun hh => hz (mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt hg)) hh)


theorem FaceRules.physical (hf : FaceRules F) (ht : ChainResponse F) (hn : 1 ≤ n)
    (z : Param) (hz : z.r₁ ≠ z.r₂)
    (hp : 0 < z.r₁ ∧ 0 < z.r₂ ∧ 0 < z.r₃ ∧ 0 < z.r₄) :
    ∃ (v : Family (2*n+1)) (e : Fin (2*n+1) → ℝ), OrthoRows v ∧
      (∀ i, Eig (z.K n) (e i) (v i)) ∧ F _ (z.form n v) := by
  obtain ⟨t,hlim,h⟩ := z.line_perturb n hz
  let S a := (z.line (t a)).K n
  choose w r ho he using fun a => real_diagonalization ((z.line (t a)).symmetric n)
  have hF (a : ℕ) : F _ ((z.line (t a)).form n (w a)) := by
    have hr := (disc_ne_zero (ho a) (he a)).mp (h a).2.1
    have hpos : 0 < (z.line (t a)).r₁ ∧ 0 < (z.line (t a)).r₂ ∧
        0 < (z.line (t a)).r₃ ∧ 0 < (z.line (t a)).r₄ := by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hp
      have h₀ := (h a).2.2.1
      have h₅ := sub_pos.mpr (h a).2.2.2
      simp only [Param.line]
      exact ⟨by positivity, by positivity, by positivity, by positivity⟩
    obtain ⟨M,hM,hc⟩ := ht n hn _ (h a).1 hpos (w a) (r a) hr (ho a) (he a)
    exact hf.congr hM fun i j => (hc i j).trans
      ((z.line (t a)).contrast_form n (w a) i j).symm
  have hmem a : w a ∈ Set.Icc (fun _ _ => (-1:ℝ)) (fun _ _ => 1) :=
    ⟨fun i j => (unit_bound ((ho a).unit i) j).1,fun i j => (unit_bound ((ho a).unit i) j).2⟩
  obtain ⟨v,_,φ,hφ,hv⟩ := isCompact_Icc.tendsto_subseq (x := w) hmem
  have ht' := hlim.comp hφ.tendsto_atTop
  have hS i j : Tendsto (fun a => S (φ a) i j) atTop (𝓝 (z.K n i j)) := by
    simpa only [Function.comp_def,Param.line_zero,S] using
      (z.analytic_line n 0 i j).continuousAt.tendsto.comp ht'
  obtain ⟨hv',e,hE⟩ := OrthoRows.eig_limit (z.K n) v (S ∘ φ) (w ∘ φ) (r ∘ φ)
    hS hv (fun a => ho _) (fun a i => he _ i)
  refine ⟨v,e,hv',hE,hf.limit (fun k => hF (φ k)) ?_⟩
  simpa only [Function.comp_def,Param.line_zero] using
    ((z.form_cont n).tendsto (0,v)).comp (ht'.prodMk_nhds hv)

theorem FaceRules.selected (hf : FaceRules F) (ht : ChainResponse F) {L : ℝ} (hl : 0 < L) :
    ∀ᶠ m in atTop, let z := selected (bPhys (2*m)) (1/Band.scale L m)
                  ∃ (v : Family (dim m)) (e : Fin (dim m) → ℝ), OrthoRows v ∧
                    (∀ i, Eig (z.K (2*m)) (e i) (v i)) ∧ F _ (z.form (2*m) v) := by
  filter_upwards [(physical_parameters hl).exact_eq,eventually_ge_atTop 1,
    bPhys_zero.eventually_lt_const (zero_lt_one' ℝ)] with m hm hk hb
  apply hf.physical ht (by omega) _ hm.2.2
  have h := bPhys_pos (2*m)
  simp only [Band.selected,chooseParam]
  constructor
  · linarith
  · exact ⟨by linarith, by linarith, by linarith⟩

end SynchronousBinary.Tsirelson.Band

