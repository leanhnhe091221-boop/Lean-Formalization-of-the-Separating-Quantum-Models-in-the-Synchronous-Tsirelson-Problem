import SynchronousBinary.Tsirelson.ThresholdCurve
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Lemma 11.3. Explicit quadratic inversion. The small parameter s
satisfies ε = s²/(uv), where u,v are the two distinguished radii.
In this parametrization the diamond coordinate is 1/s. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Threshold
open Filter Asymptotics
open scoped Topology

def interaction (α w x y : ℝ) : ℝ := x*y*(α+(x-w)*(y-w))
def quad (w s : ℝ) : ℝ := 1-w*s
def lin (α w s : ℝ) : ℝ := α*s-w*quad w s
def discriminant (α u v s z : ℝ) : ℝ :=
  lin α (u+v) s ^ 2 - 4 * quad (u+v) s * u * v * (1+z)
def regularRoot (α u v s z : ℝ) : Prop :=
  quad (u+v) s ≠ 0 ∧ 0 < discriminant α u v s z

/-- The branch whose value at s=z=0 is u, whether u < v or v < u. -/
def branch (α u v s z : ℝ) : ℝ :=
  (-lin α (u+v) s + (u-v) * Real.sqrt (discriminant α u v s z / (u-v)^2)) /
    (2 * quad (u+v) s)

theorem regular_zero (α : ℝ) {u v : ℝ} (huv : u ≠ v) : regularRoot α u v 0 0 := by
  constructor
  · simp [quad]
  · have he : discriminant α u v 0 0 = (u-v)^2 := by unfold discriminant lin quad; ring
    rw [he]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr huv)

theorem branch_zero (α : ℝ) {u v : ℝ} (huv : u ≠ v) : branch α u v 0 0 = u := by
  have he : discriminant α u v 0 0 = (u-v)^2 := by unfold discriminant lin quad; ring
  unfold branch
  rw [he, div_self (pow_ne_zero _ (sub_ne_zero.mpr huv)), Real.sqrt_one]
  unfold lin quad
  ring

theorem branch_power (α : ℝ) {u v s z : ℝ} (huv : u ≠ v)
    (hr : regularRoot α u v s z) :
    quad (u+v) s * branch α u v s z ^ 2 + lin α (u+v) s * branch α u v s z +
      u*v*(1+z) = 0 := by
  have h : ((u-v) * Real.sqrt (discriminant α u v s z / (u-v)^2))^2 =
      discriminant α u v s z := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hr.2.le (sq_nonneg _)),
      mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr huv))]
  have he := hr.1
  unfold branch
  field_simp
  unfold discriminant at h ⊢
  nlinarith

theorem branch_diamond (α : ℝ) {u v s z : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u ≠ v) (hs : s ≠ 0) (hr : regularRoot α u v s z) :
    (s^2/(u*v)) * interaction α (u+v) (branch α u v s z) (1/s) = -1-z := by
  have he := branch_power α huv hr
  unfold interaction
  field_simp
  unfold lin quad at he
  linarith

private theorem analytic_sqrt {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hp : 0 < f 0) :
    AnalyticAt ℝ (fun t => Real.sqrt (f t)) 0 := by
  have ha : AnalyticAt ℝ (fun t => Real.exp (Real.log (f t) * (1/2))) 0 :=
    ((hf.log hp).mul analyticAt_const).rexp'
  apply ha.congr
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hp)] with t ht
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]

theorem branch_analytic (α : ℝ) {u v : ℝ} (huv : u ≠ v)
    {s z : ℝ → ℝ} (hs : AnalyticAt ℝ s 0) (hz : AnalyticAt ℝ z 0)
    (hr : regularRoot α u v (s 0) (z 0)) :
    AnalyticAt ℝ (fun t => branch α u v (s t) (z t)) 0 := by
  have hn : (u-v)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr huv)
  have hq : AnalyticAt ℝ (fun t => quad (u+v) (s t)) 0 := by unfold quad; fun_prop
  have hl : AnalyticAt ℝ (fun t => lin α (u+v) (s t)) 0 := by unfold lin quad; fun_prop
  have hd : AnalyticAt ℝ (fun t => discriminant α u v (s t) (z t)) 0 := by
    unfold discriminant lin quad
    fun_prop
  have hsqrt := analytic_sqrt (hd.div analyticAt_const hn)
    (div_pos hr.2 (sq_pos_of_ne_zero (sub_ne_zero.mpr huv)))
  exact (hl.neg.add (analyticAt_const.mul hsqrt)).div (analyticAt_const.mul hq)
    (mul_ne_zero (by norm_num) hr.1)


theorem regular_near (α : ℝ) {u v : ℝ} (hu : 0 < u) (huv : u ≠ v) :
    ∀ᶠ s in 𝓝 (0:ℝ), regularRoot α u v s 0 ∧ 0 < branch α u v s 0 := by
  have h₀ := regular_zero α huv
  have hq : ContinuousAt (fun s => quad (u+v) s) 0 := by unfold quad; fun_prop
  have hd : ContinuousAt (fun s => discriminant α u v s 0) 0 := by
    unfold discriminant lin quad
    fun_prop
  have hx : AnalyticAt ℝ (fun s => branch α u v s 0) 0 :=
    branch_analytic α huv analyticAt_id analyticAt_const h₀
  have hx₀ : 0 < branch α u v 0 0 := by rw [branch_zero α huv]; exact hu
  filter_upwards [hq.eventually_ne h₀.1, hd.eventually (lt_mem_nhds h₀.2),
    hx.continuousAt.eventually (lt_mem_nhds hx₀)] with s hs hd' hx'
  exact ⟨⟨hs, hd'⟩, hx'⟩

theorem varying_near (α : ℝ) {u v s : ℝ} (huv : u ≠ v)
    (hr : regularRoot α u v s 0) (hx : 0 < branch α u v s 0)
    {z : ℝ → ℝ} (hz : AnalyticAt ℝ z 0) (hz₀ : z 0 = 0) :
    AnalyticAt ℝ (fun δ => branch α u v s (z δ)) 0 ∧
      ∀ᶠ δ in 𝓝 (0:ℝ), regularRoot α u v s (z δ) ∧ 0 < branch α u v s (z δ) := by
  have had : AnalyticAt ℝ (fun δ => branch α u v s (z δ)) 0 :=
    branch_analytic α huv analyticAt_const hz (by simpa only [hz₀] using hr)
  have hd : ContinuousAt (fun δ => discriminant α u v s (z δ)) 0 := by
    have := hz.continuousAt
    unfold discriminant
    fun_prop
  have hx₀ : 0 < branch α u v s (z 0) := by rw [hz₀]; exact hx
  have hd₀ : 0 < discriminant α u v s (z 0) := by rw [hz₀]; exact hr.2
  refine ⟨had, ?_⟩
  filter_upwards [hd.eventually (lt_mem_nhds hd₀), had.continuousAt.eventually
    (lt_mem_nhds hx₀)] with δ hd' hx'
  exact ⟨⟨hr.1, hd'⟩, hx'⟩

/-- The four moving coordinates in Lemma 11.3. -/
def sites (α : ℝ) (r : Fin 4 → ℝ) (κ β s δ : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then branch α (r 0) (r 1) s (κ*δ)
  else if i = 1 then branch α (r 1) (r 0) s (2*κ*δ + 2*κ*δ*β*δ^2)
  else r i

def coeff (α : ℝ) (r : Fin 4 → ℝ) (κ β s δ : ℝ) (i j : Fin 4) : ℝ :=
  1 + s^2/(r 0 * r 1) * interaction α (r 0 + r 1)
    (sites α r κ β s δ i) (sites α r κ β s δ j)

theorem coeff_fixed (α : ℝ) (r : Fin 4 → ℝ) (κ β κ' β' s : ℝ) :
    coeff α r κ β s 0 = coeff α r κ' β' s 0 := by
  funext i j
  simp [coeff, sites]

theorem sites_origin (α : ℝ) {r : Fin 4 → ℝ} (hr : r 0 ≠ r 1) (κ β : ℝ) (i : Fin 4) :
    sites α r κ β 0 0 i = r i := by
  simp only [sites, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
    branch_zero α hr, branch_zero α hr.symm]
  split
  · subst i; rfl
  · split
    · subst i; rfl
    · rfl

theorem sites_analytic_scale (α : ℝ) {r : Fin 4 → ℝ} (hr : r 0 ≠ r 1)
    (κ β : ℝ) (i : Fin 4) : AnalyticAt ℝ (fun s => sites α r κ β s 0 i) 0 := by
  by_cases hi : i = 0
  · simp only [sites, hi, if_true, mul_zero]
    exact branch_analytic α hr analyticAt_id analyticAt_const (regular_zero α hr)
  by_cases hi' : i = 1
  · simp only [sites, if_neg hi, if_pos hi', mul_zero, zero_mul, add_zero]
    exact branch_analytic α hr.symm analyticAt_id analyticAt_const (regular_zero α hr.symm)
  simp only [sites, if_neg hi, if_neg hi']
  exact analyticAt_const

/-- The expansion of C at δ=0 with ε=s²/(r₁r₂). Its O(s³) bound is
equivalent to O(ε^(3/2)) for fixed positive radii. -/
theorem coeff_expansion (α : ℝ) {r : Fin 4 → ℝ} (hr : r 0 ≠ r 1)
    (κ β : ℝ) (i j : Fin 4) :
    (fun s => coeff α r κ β s 0 i j - (1 + s^2/(r 0 * r 1) *
      interaction α (r 0 + r 1) (r i) (r j))) =O[𝓝 (0:ℝ)] (fun s => s^3) := by
  let g := fun s => interaction α (r 0 + r 1) (sites α r κ β s 0 i) (sites α r κ β s 0 j)
  have hg : AnalyticAt ℝ g 0 := by
    have hi := sites_analytic_scale α hr κ β i
    have hj := sites_analytic_scale α hr κ β j
    unfold g interaction
    fun_prop
  have hg₀ : g 0 = interaction α (r 0 + r 1) (r i) (r j) := by
    simp only [g, sites_origin α hr]
  have h := ((isBigO_refl (fun s : ℝ => s^2) (𝓝 0)).mul hg.differentiableAt.isBigO_sub).const_mul_left
    (r 0 * r 1)⁻¹
  refine h.congr ?_ ?_
  · intro s
    rw [hg₀]
    unfold g coeff
    ring
  · intro s; ring


/-- Bilinear form H(x)ᵀ W H(y), in scalar coordinates. -/
def form (ε α w x y : ℝ) : ℝ :=
  x * (ε * (α + w^2) * y + ε * (-w) * y^2) + x^2 * (ε * (-w) * y + ε * y^2)

theorem form_eq (ε α w x y : ℝ) : form ε α w x y = ε * interaction α w x y := by
  unfold form interaction
  ring

/-- All hypotheses on the parabolic coefficients used to invoke Proposition 11.2.
The two differences are t_p and t_h, and all six sites are strictly positive. -/
def realizes (α w ε a c : ℝ) (C : Fin 4 → Fin 4 → ℝ) : Prop :=
  ∃ (x : Fin 4 → ℝ) (g d : ℝ), (∀ i, 0 < x i) ∧ 0 < g ∧ 0 < d ∧
    (∀ i j, C i j = form ε α w (x i) (x j) - form ε α w g d) ∧
    form ε α w (x 0) d - form ε α w g d = -a ∧
    form ε α w (x 1) d - form ε α w g d - 2*(-a) = c

set_option maxHeartbeats 800000 in
theorem curved_coefficients (α : ℝ) {r : Fin 4 → ℝ} (hp : ∀ i, 0 < r i)
    (hr : r 0 ≠ r 1) (κ β : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      (∀ i j, AnalyticAt ℝ (fun δ => coeff α r κ β s δ i j) 0) ∧
      ∀ᶠ δ in 𝓝 (0:ℝ),
        realizes α (r 0 + r 1) (s^2/(r 0*r 1)) (κ*δ) (-2*(κ*δ)*β*δ^2) (coeff α r κ β s δ) := by
  filter_upwards [(regular_near α (hp 0) hr).filter_mono nhdsWithin_le_nhds,
    (regular_near α (hp 1) hr.symm).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s h₁ h₂ hs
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


def scale (r : Fin 4 → ℝ) (ε : ℝ) : ℝ := Real.sqrt ε * Real.sqrt (r 0 * r 1)

theorem scale_tendsto {r : Fin 4 → ℝ} (hp : ∀ i, 0 < r i) :
    Tendsto (scale r) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : ContinuousAt (scale r) 0 := by unfold scale; fun_prop
    simpa [scale] using (h.continuousWithinAt (s := Set.Ioi (0:ℝ))).tendsto
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mul_pos (Real.sqrt_pos.mpr hε) (Real.sqrt_pos.mpr (mul_pos (hp 0) (hp 1)))

theorem scale_squared {r : Fin 4 → ℝ} (hp : ∀ i, 0 < r i) {ε : ℝ} (he : 0 < ε) :
    scale r ε ^ 2 / (r 0 * r 1) = ε := by
  unfold scale
  have hr := mul_pos (hp 0) (hp 1)
  rw [mul_pow, Real.sq_sqrt he.le, Real.sq_sqrt hr.le, mul_div_cancel_right₀ _ hr.ne']

theorem coeff_epsilon_expansion (α : ℝ) {r : Fin 4 → ℝ} (hp : ∀ i, 0 < r i)
    (hr : r 0 ≠ r 1) (κ β : ℝ) (i j : Fin 4) :
    (fun ε => coeff α r κ β (scale r ε) 0 i j - (1 + ε * interaction α (r 0 + r 1) (r i) (r j)))
      =O[𝓝[>] (0:ℝ)] (fun ε => ε * Real.sqrt ε) := by
  have h := (coeff_expansion α hr κ β i j).comp_tendsto
    (tendsto_nhdsWithin_iff.mp (scale_tendsto hp)).1
  apply Asymptotics.IsBigO.of_const_mul_right (c := Real.sqrt (r 0 * r 1) ^ 3)
  refine h.congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε he
    simp only [Function.comp_apply, scale_squared hp (show 0 < ε from he)]
  · filter_upwards [self_mem_nhdsWithin] with ε he
    change (Real.sqrt ε * Real.sqrt (r 0 * r 1))^3 = _
    rw [mul_pow, pow_succ (Real.sqrt ε) 2, Real.sq_sqrt (show 0 < ε from he).le, mul_comm]

/-- Lemma 11.3 as a consequence of the threshold transfer rule in
Proposition 11.2. T takes the coefficient data of (11.2), including the
number of tests and the list of thresholds. -/
theorem curved_transfer (α : ℝ) {r : Fin 4 → ℝ} (hp : ∀ i, 0 < r i)
    (hr : r 0 ≠ r 1) {κ β U : ℝ} (hk : 0 < κ) (hb : 0 ≤ β) (hb' : β ≤ 1/32)
    (hu : 2 ≤ U) (μ : ℝ)
    (T : ∀ n : ℕ, (Fin 4 → Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ → (Fin n → ℝ) → Prop)
    (rule : ∀ (n : ℕ) (C : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → ℝ) (a c L ε : ℝ), 1 ≤ n →
      0 < a → realizes α (r 0 + r 1) ε a c C → Monotone (grid (n := n) a (b 0) L c) →
      T n C b a (grid a (b 0) L c)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (∀ i j, AnalyticAt ℝ (fun δ => coeff α r κ β (scale r ε) δ i j) 0) ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ),
        T ⌊(U+6)/δ⌋₊ (coeff α r κ β (scale r ε) δ) (fun _ => κ*δ*(curve U μ β 0 - 1))
          (κ*δ) (fun k => curve U μ β ((k.val+1:ℝ)*δ)) := by
  filter_upwards [(scale_tendsto hp).eventually (curved_coefficients α hp hr κ β)]
    with ε hε
  refine ⟨hε.1, ?_⟩
  filter_upwards [hε.2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    (gt_mem_nhds (show 0 < U+6 by linarith)).filter_mono nhdsWithin_le_nhds] with δ hc hd hd'
  change 0 < δ at hd
  let n := ⌊(U+6)/δ⌋₊
  have hn : (1:ℕ) ≤ n := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hd, one_mul]; exact hd'.le)
  have hn' : (n:ℝ)*δ ≤ U+6 :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (by linarith) hd.le))
  have ha := mul_pos hk hd
  have he := rule n _ (fun _ => κ*δ*(curve U μ β 0 - 1)) _ _ _ _ hn ha hc
    (grid_monotone ha hb hb' hd hn')
  rw [show grid (n := n) (κ*δ) (κ*δ*(curve U μ β 0-1)) (curve U μ β δ - curve U μ β 0)
    (-2*(κ*δ)*β*δ^2) = (fun k => curve U μ β ((k.val+1:ℝ)*δ)) from
      funext (curve_grid ha U μ β δ)] at he
  exact he

end SynchronousBinary.Tsirelson.Threshold
