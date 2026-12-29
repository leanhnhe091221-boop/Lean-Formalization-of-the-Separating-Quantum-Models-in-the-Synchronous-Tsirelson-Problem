import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

open MeasureTheory Filter Topology

/-!
# §15. A prescribed law from one family of spectral tests

Use the full positive-part transform of a probability law on [0,4]. The endpoint
argument needs just a *single* common coefficient for all thresholds, as in
(15.3). The proof below uses midpoint quadrature with one grid point omitted,
in place of approximating concave functions by arbitrary splines.
-/

noncomputable section
set_option maxHeartbeats 900000
namespace SynchronousBinary.Tsirelson.Band

abbrev Interval := ↥(Set.Icc (0 : ℝ) 4)

def hinge (y : ℝ) (x : Interval) := max ((x : ℝ) - y) 0

def calls (μ : Measure Interval) (y : Interval) : ℝ :=
  ∫ x, hinge y x ∂μ

private theorem test_integrable (μ : Measure Interval) [IsFiniteMeasure μ]
    {f : Interval → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem hinge_continuous (y : ℝ) : Continuous (hinge y) := by
  unfold hinge
  fun_prop

private theorem left_difference (μ : Measure Interval) [IsFiniteMeasure μ] (y : Interval) :
    Tendsto (fun h : ℝ => h⁻¹ * ((∫ x, hinge (y - h) x ∂μ) - calls μ y))
      (𝓝[>] 0) (𝓝 (μ.real (Set.Ici y))) := by
  let F := fun h : ℝ => fun x : Interval => h⁻¹ * (hinge (y - h) x - hinge y x)
  have hd : Tendsto (fun h => ∫ x, F h x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, (Set.Ici y).indicator (1 : Interval → ℝ) x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact Eventually.of_forall fun h =>
        ((continuous_const).mul ((hinge_continuous _).sub (hinge_continuous _))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hpos : 0 < h := hh
      refine Eventually.of_forall fun x => ?_
      have h₁ : 0 ≤ hinge (y-h) x - hinge y x := by
        unfold hinge
        exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
      have h₂ : hinge (y-h) x - hinge y x ≤ h := by
        unfold hinge
        have := le_max_left ((x : ℝ) - y) 0
        have := le_max_right ((x : ℝ) - y) 0
        rw [sub_le_iff_le_add]
        apply max_le <;> linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F h x from
        mul_nonneg (inv_nonneg.mpr hpos.le) h₁)]
      exact (inv_mul_le_iff₀ hpos).mpr (by simpa using h₂)
    · exact integrable_const _
    · refine Eventually.of_forall fun x => ?_
      by_cases hy : y ≤ x
      · rw [Set.indicator_of_mem (show x ∈ Set.Ici y from hy)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h hh
        have hh' : 0 < h := hh
        have : (y : ℝ) ≤ x := hy
        dsimp [F,hinge]
        rw [max_eq_left (by linarith),max_eq_left (by linarith),
          show (x : ℝ) - (y-h) - (x-y) = h by ring, inv_mul_cancel₀ hh'.ne']
      · rw [Set.indicator_of_notMem (show x ∉ Set.Ici y from hy)]
        have hxy : (x : ℝ) < y := lt_of_not_ge hy
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          (gt_mem_nhds (show 0 < (y : ℝ) - x by linarith))] with h hh
        have : h < (y : ℝ) - x := hh
        dsimp [F,hinge]
        rw [max_eq_right (by linarith),max_eq_right (by linarith), sub_zero,mul_zero]
  rw [integral_indicator_one measurableSet_Ici] at hd
  exact hd.congr' (Eventually.of_forall fun h => by
    dsimp [F,calls]
    rw [integral_const_mul, integral_sub (test_integrable _ (hinge_continuous _))
      (test_integrable _ (hinge_continuous _))])

/-- One-sided derivatives detect atoms as well as continuous parts. -/
theorem calls_injective {μ ν : Measure Interval} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : calls μ = calls ν) : μ = ν := by
  apply Measure.ext_of_Ici
  intro y
  rcases eq_or_lt_of_le y.property.1 with h0 | hpos
  · have he : Set.Ici y = Set.univ :=
      Set.eq_univ_of_forall fun x => show (y : ℝ) ≤ x from h0.symm.le.trans x.property.1
    simp [he]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  refine tendsto_nhds_unique_of_eventuallyEq (left_difference μ y) (left_difference ν y) ?_
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hpos)] with a ha ha'
  have ha₁ : 0 < a := ha
  have ha₂ : a < (y : ℝ) := ha'
  let b : Interval := ⟨y-a,by constructor <;> linarith [y.property.2]⟩
  change a⁻¹ * (calls μ b - calls μ y) = a⁻¹ * (calls ν b - calls ν y)
  rw [h]

def midpoint (δ : ℝ) (j : ℕ) := (j + 1/2 : ℝ) * δ

/-- The error is from at most one partially filled interval. -/
theorem midpoint_quadrature (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (x : ℝ)
    (hx : 0 ≤ x) (hxn : x ≤ n * δ) :
    |x^2 - 2 * δ * ∑ j ∈ Finset.range n, max (x - midpoint δ j) 0| ≤ δ^2 := by
  induction n generalizing x with
  | zero =>
    simp at hxn
    simp [le_antisymm hxn hx, sq_nonneg]
  | succ n ih =>
    push_cast at hxn
    rw [Finset.sum_range_succ']
    have hm : midpoint δ 0 = δ/2 := by simp [midpoint]; ring
    rw [hm]
    by_cases h : x ≤ δ
    · have he : (∑ j ∈ Finset.range n, max (x - midpoint δ (j + 1)) 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        apply max_eq_right
        unfold midpoint
        push_cast
        nlinarith [show (0 : ℝ) ≤ j by positivity]
      rw [he, zero_add]
      rcases le_total x (δ/2) with h' | h'
      · rw [max_eq_right (by linarith),mul_zero,sub_zero,abs_of_nonneg (sq_nonneg _)]
        nlinarith
      · rw [max_eq_left (by linarith), abs_le]
        constructor <;> nlinarith [sq_nonneg (δ-x)]
    · have he (j : ℕ) : x - midpoint δ (j+1) = x - δ - midpoint δ j := by
        unfold midpoint
        push_cast
        ring
      simp_rw [he]
      rw [max_eq_left (show 0 ≤ x - δ / 2 by linarith)]
      convert ih (x-δ) (by linarith) (by linarith) using 2
      ring

def total (ys : List ℝ) (x : Interval) := (ys.map (fun y => hinge y x)).sum

private theorem total_append (a b : List ℝ) (x : Interval) :
    total (a ++ b) x = total a x + total b x := by
  simp [total]

theorem total_continuous (ys : List ℝ) : Continuous (total ys) := by
  induction ys with
  | nil => exact continuous_const
  | cons y ys ih =>
    have : total (y :: ys) = fun x => hinge y x + total ys x := by
      ext
      simp [total]
    rw [this]
    exact (hinge_continuous _).add ih

/-- Approximation with one common, arbitrarily small, coefficient. -/
def Repeated (f : Interval → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ γ : ℝ in 𝓝[>] 0, ∃ ys : List ℝ,
    ∀ x, |2 * γ * total ys x - f x| ≤ ε

theorem Repeated.add {f g : Interval → ℝ} (hf : Repeated f) (hg : Repeated g) :
    Repeated (fun x => f x + g x) := by
  intro ε hε
  filter_upwards [hf (ε/2) (by linarith), hg (ε/2) (by linarith)] with γ hf' hg'
  obtain ⟨a,ha⟩ := hf'
  obtain ⟨b,hb⟩ := hg'
  refine ⟨a ++ b,fun x => ?_⟩
  rw [total_append,mul_add,abs_le]
  constructor <;> linarith [(abs_le.mp (ha x)).1,(abs_le.mp (ha x)).2,
    (abs_le.mp (hb x)).1,(abs_le.mp (hb x)).2]

theorem repeated_hinge (c y : ℝ) (hc : 0 ≤ c) (hy : 0 ≤ y) :
    Repeated (fun x => c * hinge y x) := by
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show 0 < ε/8 by linarith))] with γ hg hg'
  have hγ : 0 < γ := hg
  have hγ' : γ < ε/8 := hg'
  let n := ⌊c/(2*γ)⌋₊
  have hlo : n * (2 * γ) ≤ c :=
    (le_div_iff₀ (by positivity : 0 < 2 * γ)).mp (Nat.floor_le (by positivity))
  have hhi : c < ((n : ℝ) + 1) * (2 * γ) :=
    (div_lt_iff₀ (by positivity : 0 < 2 * γ)).mp (Nat.lt_floor_add_one _)
  refine ⟨List.replicate n y,fun x => ?_⟩
  have hyx : 0 ≤ hinge y x := le_max_right _ _
  have hx : hinge y x ≤ 4 := max_le (by linarith [x.property.2]) (by norm_num)
  simp only [total,List.map_replicate,List.sum_replicate,nsmul_eq_mul]
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right hlo hyx,
    mul_le_mul_of_nonneg_right hhi.le hyx, mul_le_mul_of_nonneg_left hx hγ.le]

theorem repeated_grid (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (s : Finset ℕ) :
    Repeated (fun x => c * ∑ j ∈ s, hinge (midpoint δ j) x) := by
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    exact Eventually.of_forall fun γ => ⟨[],fun x => by simp [total,hε.le]⟩
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj,mul_add]
    exact (repeated_hinge c _ hc (by unfold midpoint; positivity)).add ih


def Approximated (f : Interval → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ γ : ℝ in 𝓝[>] 0, ∃ (a : ℝ) (ys : List ℝ), 4 < a ∧
    ∀ x : Interval, |a * (x : ℝ)^2 - 2 * γ * total ys x - f x| ≤ ε

theorem Approximated.add {f g : Interval → ℝ} (hf : Approximated f) (hg : Approximated g) :
    Approximated (fun x => f x + g x) := by
  intro ε hε
  filter_upwards [hf (ε/2) (by linarith), hg (ε/2) (by linarith)] with γ hf' hg'
  obtain ⟨a,u,ha,hu⟩ := hf'
  obtain ⟨b,v,hb,hv⟩ := hg'
  refine ⟨a+b,u++v,by linarith,fun x => ?_⟩
  rw [total_append,abs_le]
  constructor <;> linarith [(abs_le.mp (hu x)).1,(abs_le.mp (hu x)).2,
    (abs_le.mp (hv x)).1,(abs_le.mp (hv x)).2]

/-- Omit the closest grid point to obtain a *positive* hinge, then
subtract a nonnegative multiple of the requested hinge. This works for
either sign and keeps the quadratic coefficient strictly larger than four. -/
theorem approximate_signed_hinge (r : ℝ) (y : Interval) :
    Approximated (fun x => r * hinge y x) := by
  intro ε hε
  let c := |r| + 1
  have hc : 0 < c := by unfold c; positivity
  let δ := min (ε/(8*c)) (c/16)
  have hδ : 0 < δ := by unfold δ; positivity
  have hs : δ ≤ c/16 := min_le_right _ _
  have hb : δ * (8*c) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 8*c)).mp (min_le_left _ _)
  obtain ⟨n,hn⟩ := exists_nat_gt (4/δ)
  have hN : 4 < n * δ := (div_lt_iff₀ hδ).mp hn
  let j := ⌊(y : ℝ)/δ⌋₊
  have hj : (j:ℝ)*δ ≤ y :=
    (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg y.property.1 hδ.le))
  have hj' : (y:ℝ) < ((j:ℝ)+1)*δ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
  have hjn : j ∈ Finset.range n := Finset.mem_range.mpr (by
    have : (j : ℝ) < n := lt_of_mul_lt_mul_right (hj.trans_lt
      (y.property.2.trans_lt hN)) hδ.le
    exact_mod_cast this)
  let s := (Finset.range n).erase j
  have hrep := (repeated_grid c δ hc.le hδ.le s).add
    (repeated_hinge (c-r) y (by unfold c; linarith [le_abs_self r]) y.property.1)
  filter_upwards [hrep (ε/2) (by linarith)] with γ hγ
  obtain ⟨ys,hys⟩ := hγ
  let a := c / (2 * δ)
  have ha : 4 < a := (lt_div_iff₀ (by positivity : 0 < 2 * δ)).mpr (by linarith)
  refine ⟨a,ys,ha,fun x => ?_⟩
  have hq := midpoint_quadrature δ hδ n x x.property.1 (x.property.2.trans hN.le)
  have hqa : |a * (x : ℝ)^2 - c * ∑ i ∈ Finset.range n, hinge (midpoint δ i) x| ≤
      c * δ/2 := by
    have h₁ : a * (2*δ) = c := div_mul_cancel₀ _ (by positivity : 2*δ ≠ 0)
    have h₂ : a * δ^2 = c * δ/2 := by rw [← h₁]; ring
    have := mul_le_mul_of_nonneg_left hq (show 0 ≤ a by linarith)
    rw [show a * |(x:ℝ)^2 - 2*δ*∑ i ∈ Finset.range n, max ((x:ℝ) - midpoint δ i) 0| =
      |a * ((x:ℝ)^2 - 2*δ*∑ i ∈ Finset.range n, max ((x:ℝ) - midpoint δ i) 0)| by
        rw [abs_mul,abs_of_nonneg (show 0 ≤ a by linarith)],
      mul_sub, ← mul_assoc a, h₁,h₂] at this
    exact this
  have hdist : |hinge (midpoint δ j) x - hinge y x| ≤ δ := by
    unfold hinge midpoint
    rw [abs_le]
    have h1 := le_max_left ((x:ℝ) - (j+1/2:ℝ)*δ) 0
    have h2 := le_max_right ((x:ℝ) - (j+1/2:ℝ)*δ) 0
    have h3 := le_max_left ((x:ℝ) - y) 0
    have h4 := le_max_right ((x:ℝ) - y) 0
    constructor
    · rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
      apply max_le <;> linarith
    · rw [sub_le_iff_le_add]
      apply max_le <;> linarith
  have hdist' := mul_le_mul_of_nonneg_left hdist hc.le
  rw [show c * |hinge (midpoint δ j) x - hinge y x| =
    |c * (hinge (midpoint δ j) x - hinge y x)| by rw [abs_mul,abs_of_nonneg hc.le]] at hdist'
  have h' := hys x
  unfold s at h'
  rw [Finset.sum_erase_eq_sub hjn] at h'
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h').1,(abs_le.mp h').2,
    (abs_le.mp hqa).1,(abs_le.mp hqa).2,(abs_le.mp hdist').1,(abs_le.mp hdist').2]

theorem approximate_signed_sum (s : Finset Interval) (r : Interval → ℝ) :
    Approximated (fun x => ∑ y ∈ s, r y * hinge y x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using approximate_signed_hinge 0 ⟨0,by norm_num⟩
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (approximate_signed_hinge _ _).add ih


variable {α : Type*} (μ : α → Measure Interval) [∀ t, IsProbabilityMeasure (μ t)]
  (score : α → ℝ) (S : Set α) (t : α)

/-- The reduced version of (15.3) after optimizing out the U variables.
The list may have repetitions. Its order does not affect the sum. -/
def ThresholdTransfer : Prop :=
  ∀ (γ L : ℝ), 0 < γ → γ < 1 → 20 < L → ∀ ys : List ℝ, ∃ w ∈ S,
    score w + (L/4-1) * (∫ x, (x : ℝ)^2 ∂μ w) -
      2*γ * (∫ x, total ys x ∂μ w) ≤
    score t + (L/4-1) * (∫ x, (x : ℝ)^2 ∂μ t) -
      2*γ * (∫ x, total ys x ∂μ t)

theorem integral_total (ν : Measure Interval) [IsProbabilityMeasure ν] (ys : List ℝ) :
    (∫ x, total ys x ∂ν) = (ys.map (fun y => ∫ x, hinge y x ∂ν)).sum := by
  induction ys with
  | nil => simp [total]
  | cons y ys ih =>
    have ht : total (y :: ys) = fun x => hinge y x + total ys x := by
      ext
      simp [total]
    rw [ht,integral_add (test_integrable _ (hinge_continuous _))
      (test_integrable _ (total_continuous _)),ih,List.map_cons,List.sum_cons]

theorem transfer_approximated (h : ThresholdTransfer μ score S t) (f : Interval → ℝ)
    (hf : Continuous f) (ha : Approximated f) (ε : ℝ) (hε : 0 < ε) :
    ∃ w ∈ S, score w + (∫ x, f x ∂μ w) ≤ score t + (∫ x, f x ∂μ t) + ε := by
  obtain ⟨γ,hγ,hγ',a,ys,ha',hys⟩ : ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      ∃ (a : ℝ) (ys : List ℝ), 4 < a ∧
        ∀ x : Interval, |a * (x : ℝ)^2 - 2 * γ * total ys x - f x| ≤ ε/2 := by
    apply Eventually.exists (f := 𝓝[>] (0:ℝ))
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)),
      ha (ε/2) (by linarith)] with γ hp hq hys
    exact ⟨hp,hq,hys⟩
  obtain ⟨w,hw,hw'⟩ := h γ (4*(a+1)) hγ hγ' (by linarith) ys
  rw [show 4*(a+1)/4-1=a by ring] at hw'
  have herr (z : α) :
      |a * (∫ x, (x : ℝ)^2 ∂μ z) - 2 * γ * (∫ x, total ys x ∂μ z) -
        (∫ x, f x ∂μ z)| ≤ ε/2 := by
    have h₁ : Integrable (fun x : Interval => a * (x:ℝ)^2) (μ z) :=
      test_integrable _ (by fun_prop)
    have h₂ : Integrable (fun x : Interval => 2 * γ * total ys x) (μ z) :=
      test_integrable _ (continuous_const.mul (total_continuous _))
    have h₃ : Integrable (fun x : Interval => a * (x:ℝ)^2 - 2 * γ * total ys x) (μ z) := h₁.sub h₂
    rw [← integral_const_mul,← integral_const_mul,← integral_sub h₁ h₂,
      ← integral_sub h₃ (test_integrable _ hf)]
    apply le_trans (abs_integral_le_integral_abs)
    exact (integral_mono (h₃.sub (test_integrable _ hf)).abs
      (integrable_const (ε/2)) hys).trans (by simp)
  refine ⟨w,hw,?_⟩
  linarith [(abs_le.mp (herr w)).1,(abs_le.mp (herr t)).2]

theorem transfer_signed_tests (h : ThresholdTransfer μ score S t) (s : Finset Interval)
    (r : Interval → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ w ∈ S, score w + ∑ y ∈ s, r y * calls (μ w) y ≤
      score t + (∑ y ∈ s, r y * calls (μ t) y) + ε := by
  let f := fun x => ∑ y ∈ s, r y * hinge y x
  have hc (y : Interval) : Continuous (fun x => r y * hinge y x) :=
    continuous_const.mul (hinge_continuous _)
  have he (z : α) : (∫ x, f x ∂μ z) = ∑ y ∈ s, r y * calls (μ z) y := by
    unfold f
    rw [integral_finsetSum s (fun y _ => test_integrable (μ z) (hc y))]
    simp only [integral_const_mul,calls]
  obtain ⟨w,hw,hw'⟩ := transfer_approximated μ score S t h f
    (continuous_finsetSum _ (fun y _ => hc y)) (approximate_signed_sum s r) ε hε
  rw [he,he] at hw'
  exact ⟨w,hw,hw'⟩



/-- Linear functionals continuous in the topology of pointwise convergence
use only finitely many coordinates. -/
theorem finite_tests {ι : Type*} (f : (ι → ℝ) →L[ℝ] ℝ) :
    ∃ (s : Finset ι) (r : ι → ℝ), ∀ x, f x = ∑ i ∈ s, r i * x i := by
  classical
  have hn : f ⁻¹' Set.Iio 1 ∈ 𝓝 (0 : ι → ℝ) :=
    f.continuous.continuousAt.preimage_mem_nhds (gt_mem_nhds (by simp))
  rw [nhds_pi] at hn
  obtain ⟨s,U,hU,hs⟩ := Filter.mem_pi'.mp hn
  have hzero (x : ι → ℝ) (hx : ∀ i ∈ s, x i = 0) : f x = 0 := by
    by_contra hn
    have hmem : (f x)⁻¹ • x ∈ f ⁻¹' Set.Iio 1 := by
      apply hs
      intro i hi
      rw [Pi.smul_apply,hx i hi,smul_zero]
      exact mem_of_mem_nhds (hU i)
    change f ((f x)⁻¹ • x) < 1 at hmem
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hn] at hmem
    exact lt_irrefl _ hmem
  let e := fun i : ι => (Pi.single i 1 : ι → ℝ)
  refine ⟨s,fun i => f (e i),fun x => ?_⟩
  have he := hzero (x - ∑ i ∈ s, x i • e i) (by
    intro i hi
    simp [e,Finset.sum_apply,Pi.single_apply,hi])
  rw [map_sub,map_sum,sub_eq_zero] at he
  simpa only [map_smul,smul_eq_mul,mul_comm] using he

def graph : Set ((Interval → ℝ) × ℝ) :=
  (fun w => (calls (μ w),score w)) '' S

/-- Proposition 15.2, from the reduced threshold inequality and compact
convexity of the matrix-limit pairs. There is one common competitor for
the whole probability law and the original score. -/
theorem prescribe_law (h : ThresholdTransfer μ score S t)
    (hc : IsCompact (graph μ score S)) (hv : Convex ℝ (graph μ score S)) :
    ∃ w ∈ S, μ w = μ t ∧ score w ≤ score t := by
  classical
  by_contra hn
  let B := ({calls (μ t)} : Set (Interval → ℝ)) ×ˢ Set.Iic (score t)
  have hdisj : Disjoint B (graph μ score S) := by
    rw [Set.disjoint_left]
    rintro _ hb ⟨w,hw,rfl⟩
    exact hn ⟨w,hw,calls_injective (show calls (μ w) = calls (μ t) from hb.1),hb.2⟩
  have hbc : IsClosed B := isClosed_singleton.prod isClosed_Iic
  have hbv : Convex ℝ B := (convex_singleton _).prod (convex_Iic _)
  obtain ⟨f,u,v,hb,huv,hk⟩ := geometric_hahn_banach_closed_compact hbv hbc hv hc hdisj
  let d := f (0,1)
  let ℓ : (Interval → ℝ) →L[ℝ] ℝ :=
    f.comp (ContinuousLinearMap.inl ℝ (Interval → ℝ) ℝ)
  obtain ⟨s,r,hr⟩ := finite_tests ℓ
  have hform (x : Interval → ℝ) (z : ℝ) :
      f (x,z) = (∑ i ∈ s, r i * x i) + d*z := by
    rw [← hr]
    change f (x,z) = f (x,0) + f (0,1)*z
    rw [mul_comm,← smul_eq_mul,← map_smul,← map_add]
    simp
  have hb' (z : ℝ) (hz : z ≤ score t) :
      (∑ i ∈ s, r i * calls (μ t) i) + d*z < u := by
    rw [← hform]
    exact hb _ ⟨rfl,hz⟩
  have ht := hb' (score t) le_rfl
  have hd : 0 ≤ d := by
    by_contra! hd
    let a := (u - ((∑ i ∈ s, r i * calls (μ t) i) + d*score t))/(-d)
    have ha : 0 < a := div_pos (sub_pos.mpr ht) (neg_pos.mpr hd)
    have he : a * (-d) = u - ((∑ i ∈ s, r i * calls (μ t) i) + d*score t) :=
      div_mul_cancel₀ _ (neg_pos.mpr hd).ne'
    linarith [hb' (score t - a) (by linarith)]
  obtain ⟨z,hz,_⟩ := h (1/2) 21 (by norm_num) (by norm_num) (by norm_num) []
  have hne : (graph μ score S).Nonempty := ⟨_,z,hz,rfl⟩
  obtain ⟨p,_,hp⟩ := hc.exists_isMinOn hne continuous_snd.continuousOn
  let R := |score t - p.2| + 1
  have hR : 0 < R := by unfold R; positivity
  let δ := (v-u)/(4*R)
  have hδ : 0 < δ := div_pos (sub_pos.mpr huv) (by positivity)
  have hδR : δ * (4 * R) = v-u := div_mul_cancel₀ _ (by positivity : 4 * R ≠ 0)
  let D := d+δ
  have hD : 0 < D := add_pos_of_nonneg_of_pos hd hδ
  obtain ⟨w,hw,hw'⟩ := transfer_signed_tests μ score S t h s (fun i => r i / D)
    ((v-u)/(4*D)) (div_pos (sub_pos.mpr huv) (by positivity))
  have hwg : (calls (μ w),score w) ∈ graph μ score S := ⟨w,hw,rfl⟩
  have hkw := hk _ hwg
  rw [hform] at hkw
  have hbound : p.2 ≤ score w := hp hwg
  have hdiff : δ * (score t - score w) ≤ δ * R := by
    apply mul_le_mul_of_nonneg_left _ hδ.le
    unfold R
    linarith [le_abs_self (score t-p.2)]
  have he (x : Interval → ℝ) : D * (∑ i ∈ s, r i / D * x i) =
      (∑ i ∈ s, r i * x i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  have hgap : D * ((v-u)/(4*D)) = (v-u)/4 := by field_simp
  have hm := mul_le_mul_of_nonneg_left hw' hD.le
  simp only [mul_add,he,hgap] at hm
  unfold D at hm
  linarith

end SynchronousBinary.Tsirelson.Band

