import SynchronousBinary.Tsirelson.ThresholdFiveFlow

/-! §§11.3 and 12.2. The perturbation ε is fixed before choosing κ, β and
the phase parameter μ. Only the elementary regularity of the two branches
at increment zero is needed uniformly, while the δ-neighborhood may shrink. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

namespace SynchronousBinary.Tsirelson.Threshold
open Filter
open scoped Topology

theorem uniform_coefficients (α : ℝ) {r : Fin 4 → ℝ} (hp : ∀ i, 0 < r i)
    (hr : r 0 ≠ r 1) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ κ β : ℝ,
      (∀ i j, AnalyticAt ℝ (fun δ => coeff α r κ β s δ i j) 0) ∧
      ∀ᶠ δ in 𝓝 (0:ℝ),
        realizes α (r 0 + r 1) (s^2/(r 0*r 1)) (κ*δ) (-2*(κ*δ)*β*δ^2) (coeff α r κ β s δ) := by
  filter_upwards [(regular_near α (hp 0) hr).filter_mono nhdsWithin_le_nhds,
    (regular_near α (hp 1) hr.symm).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s h₁ h₂ hs
  intro κ β
  change 0 < s at hs
  obtain ⟨h₁a, h₁r⟩ := varying_near α hr h₁.1 h₁.2
    (z := fun δ => κ*δ) (by fun_prop) (by ring)
  obtain ⟨h₂a, h₂r⟩ := varying_near α hr.symm h₂.1 h₂.2
    (z := fun δ => 2*κ*δ + 2*κ*δ*β*δ^2) (by fun_prop) (by ring)
  have he (i : Fin 4) : AnalyticAt ℝ (fun δ => sites α r κ β s δ i) 0 := by
    by_cases hi : i = 0
    · simpa only [sites, if_pos hi] using h₁a
    by_cases hi' : i = 1
    · simpa only [sites, if_neg hi, if_pos hi'] using h₂a
    simp only [sites, if_neg hi, if_neg hi']
    exact analyticAt_const
  constructor
  · intro i j
    have hi := he i
    have hj := he j
    unfold coeff interaction
    fun_prop
  filter_upwards [h₁r, h₂r] with δ hd₁ hd₂
  let g := branch α (r 0) (r 1) s 0
  have hg : form (s^2/(r 0*r 1)) α (r 0+r 1) g (1/s) = -1 := by
    rw [form_eq]
    simpa only [sub_zero] using branch_diamond α (hp 0) (hp 1) hr hs.ne' h₁.1
  refine ⟨sites α r κ β s δ, g, 1/s, ?_, h₁.2, by positivity, ?_, ?_, ?_⟩
  · intro i
    unfold sites
    split
    · exact hd₁.2
    split
    · exact hd₂.2
    · exact hp i
  · intro i j
    rw [hg, form_eq]
    unfold coeff
    ring
  · rw [hg, form_eq]
    simp only [sites, if_true, branch_diamond α (hp 0) (hp 1) hr hs.ne' hd₁.1]
    ring
  · have h := branch_diamond α (hp 1) (hp 0) hr.symm hs.ne' hd₂.1
    rw [mul_comm (r 1) (r 0), add_comm (r 1) (r 0)] at h
    rw [hg, form_eq]
    simp only [sites, if_neg (by decide : (1:Fin 4) ≠ 0), if_true, h]
    ring


/-- Strengthened order of quantifiers for the restricted source in §17. -/
theorem uniform_five (phys : Physical.PhysicalInputFive) (α : ℝ) {r : Fin 4 → ℝ}
    (hp : ∀ i, 0 < r i) (hr : r 0 ≠ r 1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {κ β U : ℝ}, 0 < κ → 0 ≤ β → β ≤ 1/32 → 2 ≤ U →
    ∀ μ : ℝ, (∀ i j, AnalyticAt ℝ (fun δ => coeff α r κ β (scale r ε) δ i j) 0) ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ),
        SpectralTransferFive ⌊(U+6)/δ⌋₊ (coeff α r κ β (scale r ε) δ)
          (fun _ => κ*δ*(curve U μ β 0 - 1)) (κ*δ) (fun k => curve U μ β ((k.val+1:ℝ)*δ)) := by
  filter_upwards [(scale_tendsto hp).eventually (uniform_coefficients α hp hr)] with ε h
  intro κ β U hk hb hb' hu μ
  have hε := h κ β
  refine ⟨hε.1, ?_⟩
  filter_upwards [hε.2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    (gt_mem_nhds (show 0 < U+6 by linarith)).filter_mono nhdsWithin_le_nhds] with δ hc hd hd'
  change 0 < δ at hd
  let n := ⌊(U+6)/δ⌋₊
  have hn : (1:ℕ) ≤ n := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hd, one_mul]; exact hd'.le)
  have hn' : (n:ℝ)*δ ≤ U+6 :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (by linarith) hd.le))
  have ha := mul_pos hk hd
  have he := spectral_realized_five phys α (r 0 + r 1) n _ (fun _ => κ*δ*(curve U μ β 0 - 1)) _ _ _ _ hn ha hc
    (grid_monotone ha hb hb' hd hn')
  rw [show grid (n := n) (κ*δ) (κ*δ*(curve U μ β 0-1)) (curve U μ β δ - curve U μ β 0)
    (-2*(κ*δ)*β*δ^2) = (fun k => curve U μ β ((k.val+1:ℝ)*δ)) from
      funext (curve_grid ha U μ β δ)] at he
  exact he

end SynchronousBinary.Tsirelson.Threshold
