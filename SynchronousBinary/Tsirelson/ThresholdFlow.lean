import SynchronousBinary.Tsirelson.ThresholdPhase
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The real Kronecker flow and the differentiable perturbation in Lemma 11.4. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Threshold
open Filter MeasureTheory UnitAddTorus
open scoped Topology
variable {ι : Type*} [Fintype ι]

def flow (x : ι → ℝ) (t : ℝ) : UnitAddTorus ι := fun i => ((t * x i : ℝ) : UnitAddCircle)

omit [Fintype ι] in
theorem flow_add (x : ι → ℝ) (t u : ℝ) : flow x (t+u) = flow x t + flow x u := by
  ext i
  simp only [flow, Pi.add_apply, add_mul, AddCircle.coe_add]

private theorem mode_add (n : ι → ℤ) (x y : UnitAddTorus ι) :
    mFourier n (x + y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private theorem mode_flow (x : ι → ℝ) (t : ℝ) (n : ι → ℤ) :
    mFourier n (flow x t) =
      Complex.exp (2 * Real.pi * Complex.I * (t * (∑ i, (n i:ℝ)*x i) : ℝ)) := by
  simp only [mFourier, ContinuousMap.coe_mk, flow, fourier_coe_apply,
    Complex.ofReal_one, div_one, ← Complex.exp_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_intCast]
  ring

private theorem mode_ne_one (x : ι → ℝ) (hx : noRelation x) (n : ι → ℤ) (hn : n ≠ 0) :
    ∃ t : ℝ, mFourier n (flow x t) ≠ 1 := by
  let a := ∑ i, (n i:ℝ)*x i
  have ha : a ≠ 0 := hx n hn
  refine ⟨(1/2)/a, ?_⟩
  rw [mode_flow, div_mul_cancel₀ _ ha]
  rw [show (2:ℂ) * Real.pi * Complex.I * ((1/2:ℝ):ℂ) = Real.pi * Complex.I by
    push_cast; ring, Complex.exp_pi_mul_I]
  norm_num


local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem invariant_mode (x : ι → ℝ) (hx : noRelation x)
    (f : C(UnitAddTorus ι, ℂ)) (hi : ∀ y t, f (y + flow x t) = f y)
    (n : ι → ℤ) (hn : n ≠ 0) : mFourierCoeff f n = 0 := by
  obtain ⟨t, ht⟩ := mode_ne_one x hx (-n) (neg_ne_zero.mpr hn)
  have he : mFourier (-n) (flow x t) * mFourierCoeff f n = mFourierCoeff f n := by
    unfold mFourierCoeff
    simp only [smul_eq_mul]
    rw [← integral_const_mul, ← integral_add_right_eq_self
      (fun y => mFourier (-n) y * f y) (flow x t)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [mode_add, hi]
    ring
  exact (mul_eq_zero.mp (show (mFourier (-n) (flow x t) - 1) * mFourierCoeff f n = 0 by
    rw [sub_mul, he, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr ht)

theorem invariant_constant (x : ι → ℝ) (hx : noRelation x)
    (f : C(UnitAddTorus ι, ℂ)) (hi : ∀ y t, f (y + flow x t) = f y)
    (y : UnitAddTorus ι) : f y = mFourierCoeff f 0 := by
  classical
  have hz := invariant_mode x hx f hi
  have h : Summable (mFourierCoeff f) := (hasSum_single 0 hz).summable
  have hs := hasSum_mFourier_series_apply_of_summable h y
  have hp := hasSum_single (f := fun n => mFourierCoeff f n • mFourier n y) 0
    (fun n hn => by rw [hz n hn, zero_smul])
  simpa [mFourier_zero] using hs.unique hp

/-- Kronecker's density theorem for a continuous one-parameter flow.
The distance to the orbit is invariant, hence all its nonconstant
Fourier coefficients vanish. -/
theorem flow_dense (x : ι → ℝ) (hx : noRelation x) : DenseRange (flow x) := by
  let R := Set.range (flow x)
  let f : C(UnitAddTorus ι, ℂ) := ⟨fun y => (Metric.infDist y R : ℂ),
    Complex.continuous_ofReal.comp (Metric.continuous_infDist_pt _)⟩
  have hr (t : ℝ) : (fun z => z + flow x t) '' R = R := by
    ext y
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨s+t, flow_add x s t⟩
    · rintro ⟨s, rfl⟩
      exact ⟨flow x (s-t), ⟨_, rfl⟩, by dsimp only; rw [← flow_add, sub_add_cancel]⟩
  have hi (y : UnitAddTorus ι) (t : ℝ) : f (y + flow x t) = f y := by
    have he := Metric.infDist_image (x := y) (t := R) (isometry_add_right (flow x t))
    rw [hr t] at he
    exact congrArg Complex.ofReal he
  intro y
  apply (Metric.mem_closure_iff_infDist_zero (Set.range_nonempty (flow x))).mpr
  have he := (invariant_constant x hx f hi y).trans (invariant_constant x hx f hi (flow x 0)).symm
  change (Metric.infDist y R : ℂ) = (Metric.infDist (flow x 0) R : ℂ) at he
  rw [Metric.infDist_zero_of_mem (show flow x 0 ∈ R from ⟨0, rfl⟩)] at he
  exact Complex.ofReal_injective he


omit [Fintype ι] in
theorem flow_sub (x : ι → ℝ) (t u : ℝ) : flow x (t-u) = flow x t - flow x u := by
  ext i
  simp only [flow, Pi.sub_apply, sub_mul, AddCircle.coe_sub]

/-- In a compact torus there are arbitrarily large return times. -/
theorem flow_recurrence (x : ι → ℝ) :
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ Tendsto (fun n => flow x (r n)) atTop (𝓝 0) := by
  obtain ⟨z, φ, hφ, hz⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => flow x n)
  let k := fun n => φ n + n
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_left n (φ n)) tendsto_id
  let r := fun n => (φ (k n) : ℝ) - φ n
  have hr (n : ℕ) : (n:ℝ) ≤ r n := by
    unfold r
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast (show φ n + n ≤ φ (k n) from hφ.id_le (k n))
  refine ⟨r, tendsto_atTop_mono hr tendsto_natCast_atTop_atTop, ?_⟩
  have h := (hz.comp hk).sub hz
  simpa only [r, flow_sub, Function.comp_apply, sub_self] using h

theorem flow_tail_dense (x : ι → ℝ) (hx : noRelation x)
    (y : UnitAddTorus ι) (T : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ t > T, dist (flow x t) y < δ := by
  obtain ⟨u, hu⟩ := (flow_dense x hx).exists_dist_lt y hd
  obtain ⟨r, hr, hr'⟩ := flow_recurrence x
  have ht : Tendsto (fun n => flow x (u+r n)) atTop (𝓝 (flow x u)) := by
    simp only [flow_add]
    simpa only [add_zero] using (tendsto_const_nhds (x := flow x u)).add hr'
  have hd' := (ht.dist (tendsto_const_nhds (x := y))).eventually
    (gt_mem_nhds (show dist (flow x u) y < δ by rwa [dist_comm]))
  obtain ⟨n, hn, he⟩ := (((tendsto_atTop_add_const_left _ u hr).eventually
    (eventually_gt_atTop T)).and hd').exists
  exact ⟨u + r n, hn, he⟩

theorem flow_sequence (x : ι → ℝ) (hx : noRelation x) (y : UnitAddTorus ι) :
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Tendsto t atTop atTop ∧
      Tendsto (fun n => flow x (t n)) atTop (𝓝 y) := by
  choose t ht hd using fun n : ℕ => flow_tail_dense x hx y n
    (show 0 < (1:ℝ)/(n+1) by positivity)
  refine ⟨t, fun n => lt_of_le_of_lt (Nat.cast_nonneg _) (ht n),
    tendsto_atTop_mono (fun n => (ht n).le) tendsto_natCast_atTop_atTop, ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- Second part of Lemma 11.4. The first-order variation shifts the
target by a fixed vector, and the residual converges to zero. -/
theorem varying_flow (f : ι → ℝ → ℝ) (hf : ∀ i, DifferentiableAt ℝ (f i) 0)
    (hx : noRelation (fun i => f i 0)) (y : UnitAddTorus ι) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ StrictAnti δ ∧ Tendsto δ atTop (𝓝[>] 0) ∧
      Tendsto (fun n i => ((f i (δ n) / δ n : ℝ) : UnitAddCircle)) atTop (𝓝 y) := by
  let d := fun i => ((deriv (f i) 0 : ℝ) : UnitAddCircle)
  obtain ⟨t, ht, hinf, hflow⟩ := flow_sequence _ hx (y - d)
  let δ := fun n => (t n)⁻¹
  have hd : Tendsto δ atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp hinf
  obtain ⟨φ, hφ, hmono⟩ := strictMono_subseq_of_tendsto_atTop hinf
  refine ⟨δ ∘ φ, fun n => inv_pos.mpr (ht _), ?_, hd.comp hφ.tendsto_atTop, ?_⟩
  · intro i j hij
    exact (inv_lt_inv₀ (ht _) (ht _)).mpr (hmono hij)
  suffices hh : Tendsto (fun n i => ((f i (δ n) / δ n : ℝ) : UnitAddCircle)) atTop (𝓝 y) from
    hh.comp hφ.tendsto_atTop
  let e := fun n i => ((t n * (f i (δ n) - f i 0) : ℝ) : UnitAddCircle)
  have he : Tendsto e atTop (𝓝 d) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hs := ((hf i).hasDerivAt.tendsto_slope_zero_right).comp hd
    have h := ((AddCircle.continuous_mk' (1:ℝ)).continuousAt.tendsto.comp hs)
    simpa only [e, d, δ, Function.comp_def, zero_add, inv_inv, smul_eq_mul] using! h
  have hsum := hflow.add he
  rw [sub_add_cancel] at hsum
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  funext i
  simp only [e, flow, Pi.add_apply, ← AddCircle.coe_add, δ, div_inv_eq_mul]
  congr 1
  ring


/-- The differentiable variations of the eigenvalues in Lemma 11.4.
Convergence is in the compact quotient (ℝ/ℤ)^ι, including at the seam. -/
theorem phase_sequencing {U μ β : ℝ} (lam : ι → ℝ → ℝ)
    (hl : ∀ i, DifferentiableAt ℝ (lam i) 0)
    (hp : ∀ i, 0 < 1 - 4*β*(lam i 0 - μ))
    (hx : noRelation (fun i => invCurve U μ β (lam i 0))) (y : UnitAddTorus ι) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ StrictAnti δ ∧ Tendsto δ atTop (𝓝[>] 0) ∧
      Tendsto (fun n i => ((invCurve U μ β (lam i (δ n)) / δ n : ℝ) : UnitAddCircle))
        atTop (𝓝 y) := by
  refine varying_flow (fun i t => invCurve U μ β (lam i t)) ?_ hx y
  intro i
  have h : DifferentiableAt ℝ (fun t => 1 - 4*β*(lam i t - μ)) 0 := by
    have hli := hl i
    fun_prop
  have hr := h.sqrt (hp i).ne'
  unfold invCurve rad
  fun_prop

end SynchronousBinary.Tsirelson.Threshold
