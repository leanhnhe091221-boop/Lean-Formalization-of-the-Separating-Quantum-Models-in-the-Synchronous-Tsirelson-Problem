import SynchronousBinary.Six.Analysis.SixKernelBounds

/-! Integrate first in the spatial parameter, then sum over round trips.
A varying sequence of tracial models is allowed: convergence is uniform,
not a pointwise limit taken after selecting one model. -/
noncomputable section
namespace SynchronousBinary.Six.ClockIntegral.Kernel
open Filter Real MeasureTheory Set
open scoped Topology
variable {I J : Type} [Fintype I] [Fintype J]

private def envelope (η C : ℝ) (n : ℕ) (s : ℝ) := C*exp ((-η*((n:ℝ)+1))*s)/((n:ℝ)+1)
private def tailBound (η C : ℝ) (n : ℕ) := C/η*(1/((n:ℝ)+1)^2)
private lemma integrable_envelope {η : ℝ} (e0 : 0<η) (C : ℝ) (n : ℕ) : IntegrableOn (envelope η C n) (Ioi 0) :=
  ((integrableOn_exp_mul_Ioi (a := -η*((n:ℝ)+1)) (mul_neg_of_neg_of_pos (neg_lt_zero.mpr e0) (by positivity)) 0).const_mul C).div_const _
private lemma integral_envelope {η : ℝ} (e0 : 0<η) (C : ℝ) (n : ℕ) : ∫ s in Ioi 0,envelope η C n s=tailBound η C n := by
  simp only [envelope,integral_div,integral_const_mul,integral_exp_mul_Ioi (mul_neg_of_neg_of_pos (neg_lt_zero.mpr e0) (by positivity : 0<(n:ℝ)+1)),mul_zero,Real.exp_zero,tailBound]; field_simp
private lemma tail_summable (η C : ℝ) : Summable (tailBound η C) := by
  apply Summable.mul_left; simpa only [Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).mpr ((Real.summable_one_div_nat_pow (p:=2)).mpr (by decide)))

variable (k : Kernel I J) (M : Model I J)
lemma mode_integrable {η C : ℝ} (e0 : 0<η) (ctrl : k.Controlled η C) (n : ℕ) : IntegrableOn (k.mode M n) (Ioi 0) := by
  apply (integrable_envelope e0 C n).mono' (k.mode_cont M n).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact k.major_bound M e0 ctrl n hs.le
lemma mode_integrals {η C : ℝ} (e0 : 0<η) (ctrl : k.Controlled η C) :
    HasSum (fun n : ℕ=>∫ s in Ioi 0,k.mode M n s) (∫ s in Ioi 0,∑' n : ℕ,k.mode M n s) := by
  apply hasSum_integral_of_summable_integral_norm (k.mode_integrable M e0 ctrl)
  apply (tail_summable η C).of_nonneg_of_le (fun n=>integral_nonneg (fun _=>norm_nonneg _)); intro n
  rw [←integral_envelope e0]; apply integral_mono_ae (k.mode_integrable M e0 ctrl n).norm (integrable_envelope e0 C n)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact k.major_bound M e0 ctrl n hs.le

variable (X : ℕ→Kernel I J) (Y : Kernel I J) (W : ℕ→Model I J)
private def error (n : ℕ) (t : ℕ) (s : ℝ) := (X n).mode (W n) t s-Y.mode (W n) t s

def Converges : Prop := ∀ s,0<s → Tendsto (fun n=>(X n).left s) atTop (𝓝 (Y.left s)) ∧
    Tendsto (fun n=>(X n).right s) atTop (𝓝 (Y.right s)) ∧ Tendsto (fun n=>(X n).weight s) atTop (𝓝 (Y.weight s))

private lemma point_error {η C : ℝ} (e0 : 0<η) (hx : ∀ᶠ n in atTop,(X n).Controlled η C) (hy : Y.Controlled η C) (cv : Converges X Y) (t : ℕ) {s : ℝ} (s0 : 0<s) :
    Tendsto (fun n=>error X Y W n t s) atTop (𝓝 0) := by
  obtain ⟨l,r,w⟩ := cv s s0
  have left := (l.sub (tendsto_const_nhds (x:=Y.left s))).norm
  have right := (r.sub (tendsto_const_nhds (x:=Y.right s))).norm
  have wt := (w.sub (tendsto_const_nhds (x:=Y.weight s))).abs
  have lim := (wt.div_const ((t:ℝ)+1)).add ((left.add right).const_mul |Y.weight s|)
  simp only [sub_self,norm_zero,abs_zero,zero_div,add_zero,mul_zero] at lim
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr; apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) _ lim
  filter_upwards [hx] with n hn; exact (X n).local_diff (W n) Y e0 hn hy t s0.le

private lemma error_major {η C : ℝ} (e0 : 0<η) {n : ℕ} (cx : (X n).Controlled η C) (cy : Y.Controlled η C) (t : ℕ) {s : ℝ} (s0 : 0≤s) :
    ‖error X Y W n t s‖≤envelope η (2*C) t s := by
  have a := (X n).major_bound (W n) e0 cx t s0; have b := Y.major_bound (W n) e0 cy t s0
  exact (abs_sub _ _).trans ((add_le_add a b).trans_eq (by dsimp [envelope]; ring))

private lemma integrated_error {η C : ℝ} (e0 : 0<η) (hx : ∀ᶠ n in atTop,(X n).Controlled η C) (hy : Y.Controlled η C) (cv : Converges X Y) (t : ℕ) :
    Tendsto (fun n=>∫ s in Ioi 0,error X Y W n t s) atTop (𝓝 0) := by
  have meas (n : ℕ) : Continuous (error X Y W n t) := ((X n).mode_cont (W n) t).sub (Y.mode_cont (W n) t)
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi 0)) (f:=fun _ : ℝ=> (0:ℝ)) (envelope η (2*C) t)
    (Eventually.of_forall (fun n=>(meas n).aestronglyMeasurable)) (hx.mono (fun n hn=>by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact error_major X Y W e0 hn hy t hs.le)) (integrable_envelope e0 (2*C) t) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact point_error X Y W e0 hx hy cv t hs)
  simpa only [integral_zero] using h

/-- Uniformity expressed by arbitrary model sequences. PVM algebras,
dimensions and the traces may all vary with the scale. -/
theorem uniform_series {η C : ℝ} (e0 : 0<η) (hx : ∀ᶠ n in atTop,(X n).Controlled η C) (hy : Y.Controlled η C) (cv : Converges X Y) :
    Tendsto (fun n=>(X n).series (W n)-Y.series (W n)) atTop (𝓝 0) := by
  let B := tailBound η (2*C)
  have h := tendsto_tsum_of_dominated_convergence (bound:=B) (tail_summable η (2*C)) (integrated_error X Y W e0 hx hy cv) (by
    filter_upwards [hx] with n hn t
    change ‖∫ s in Ioi 0,error X Y W n t s‖≤tailBound η (2*C) t; rw [←integral_envelope e0]
    apply norm_integral_le_of_norm_le (integrable_envelope e0 (2*C) t); filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact error_major X Y W e0 hn hy t hs.le)
  simp only [tsum_zero] at h; apply (show -(0:ℝ)=0 by simp) ▸ h.neg.congr'
  filter_upwards [hx] with n hn
  have id (t) : (∫ s in Ioi 0,error X Y W n t s)=(∫ s in Ioi 0,(X n).mode (W n) t s)-(∫ s in Ioi 0,Y.mode (W n) t s) :=
    integral_sub ((X n).mode_integrable (W n) e0 hn t) (Y.mode_integrable (W n) e0 hy t)
  dsimp only [series]; simp_rw [id]; rw [((X n).mode_integrals (W n) e0 hn).summable.tsum_sub (Y.mode_integrals (W n) e0 hy).summable]; ring

end SynchronousBinary.Six.ClockIntegral.Kernel
