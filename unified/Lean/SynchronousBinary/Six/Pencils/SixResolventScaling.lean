import SynchronousBinary.Six.Analysis.SixUniformKernel

/-! Passage from the decaying resolvent root to the clock score, uniformly
for varying PVMs. The finite-interval to free-resolvent identity is separate. -/
noncomputable section
namespace SynchronousBinary.Six.Path.Dispersion
open Real Set Filter MeasureTheory ClockIntegral
open scoped Real Topology
variable {I J : Type} [Fintype I] [Fintype J]

def physical {θ : ℝ} (h0 : 0<θ) (hπ : θ<π/2) (T : ℝ) (p : I→ℕ) (q : J→ℕ) : Kernel I J :=
  ⟨fun s i=>coefficient θ T (p i) s,fun s j=>coefficient θ T (q j) s,jacobian θ T,fun _=>continuous_coefficient ..,fun _=>continuous_coefficient ..,continuous_jacobian h0 hπ T⟩
def target (a α : I→ℝ) (b β : J→ℝ) : Kernel I J :=
  ⟨fun s i=>ideal (a i) (α i) s,fun s j=>ideal (b j) (β j) s,fun _=>1,fun _=>by unfold ideal; fun_prop,fun _=>by unfold ideal; fun_prop,continuous_const⟩

def weightBound (θ : ℝ) := 1+(1+(sin θ)⁻¹)/sin θ
omit [Fintype I] [Fintype J] in
lemma physical_control {θ η T : ℝ} (h0 : 0<θ) (hπ : θ<π/2) (T0 : 0<T) (e0 : 0<η) (size : 1/(2*sin θ*η)≤T)
    (p : I→ℕ) (q : J→ℕ) (pl : ∀ i,η*sin θ≤(p i:ℝ)/T) (ql : ∀ j,η*sin θ≤(q j:ℝ)/T) :
    (physical h0 hπ T p q).Controlled η (weightBound θ) := by
  intro s s0; have sp := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith only [hπ,Real.pi_pos]); let t := parameter θ T s
  have t0 : 0≤t := by dsimp [t,parameter]; positivity
  have bd (m : ℕ) (lo : η*sin θ≤(m:ℝ)/T) : ‖coefficient θ T m s‖≤exp (-η*s) := by
    rw [coefficient_norm]; apply Real.exp_le_exp.mpr; rw [le_div_iff₀ T0] at lo; dsimp [parameter]; field_simp; nlinarith only [mul_le_mul_of_nonneg_right lo s0]
  refine ⟨fun i=>bd (p i) (pl i),fun j=>bd (q j) (ql j),?_⟩
  change |speed θ t/(2*sin θ)|≤weightBound θ*exp (η*s)
  obtain ⟨v0,v1⟩ := speed_bound h0 hπ t0
  have small : t≤η*s := by
    rw [div_le_iff₀ (by positivity : 0<2*sin θ*η)] at size
    dsimp [t,parameter]; rw [div_le_iff₀ (by positivity)]; nlinarith only [mul_le_mul_of_nonneg_left size s0]
  rw [abs_of_pos (div_pos v0 (by positivity))]
  calc _ ≤ (2*(1+(sin θ)⁻¹)*exp t)/(2*sin θ) := div_le_div_of_nonneg_right v1 (by positivity)
       _ = ((1+(sin θ)⁻¹)/sin θ)*exp t := by ring
       _ ≤ weightBound θ*exp (η*s) := mul_le_mul (by dsimp [weightBound]; linarith) (Real.exp_le_exp.mpr small) (Real.exp_pos _).le (by dsimp [weightBound]; positivity)

omit [Fintype I] [Fintype J] in
private lemma ideal_control {θ η : ℝ} (sp : 0<sin θ) (e0 : 0<η) (a α : I→ℝ) (b β : J→ℝ) (al : ∀ i,η≤a i) (bl : ∀ j,η≤b j) :
    (target a α b β).Controlled η (weightBound θ) := by
  intro s s0
  have bd (v φ : ℝ) (le : η≤v) : ‖ideal v φ s‖≤exp (-η*s) := by
    rw [ideal,Complex.norm_exp]; simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg le) s0)
  refine ⟨fun i=>bd _ _ (al i),fun j=>bd _ _ (bl j),?_⟩; change |(1:ℝ)|≤_; rw [abs_one]
  exact one_le_mul_of_one_le_of_one_le (by dsimp [weightBound]; exact le_add_of_nonneg_right (by positivity)) (Real.one_le_exp (mul_nonneg e0.le s0))

/-- Uniform integrability and summability data for all sufficiently large
physical clocks, with constants independent of the model. -/
theorem eventual_control [Nonempty I] [Nonempty J] {θ : ℝ} (h0 : 0<θ) (hπ : θ<π/2)
    (T : ℕ→ℝ) (tp : ∀ n,0<T n) (ht : Tendsto T atTop atTop) (p : ℕ→I→ℕ) (q : ℕ→J→ℕ) (a : I→ℝ) (b : J→ℝ)
    (a0 : ∀ i,0<a i) (b0 : ∀ j,0<b j) (pl : ∀ i,Tendsto (fun n=>(p n i:ℝ)/T n) atTop (𝓝 (a i*sin θ)))
    (ql : ∀ j,Tendsto (fun n=>(q n j:ℝ)/T n) atTop (𝓝 (b j*sin θ))) :
    ∃ η : ℝ,0<η ∧ (∀ i,η≤a i) ∧ (∀ j,η≤b j) ∧ ∀ᶠ n in atTop,(physical h0 hπ (T n) (p n) (q n)).Controlled η (weightBound θ) := by
  obtain ⟨i₀,_,ai⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  obtain ⟨j₀,_,bj⟩ := Finset.exists_min_image Finset.univ b Finset.univ_nonempty
  let η := min (a i₀) (b j₀)/2; have e0 : 0<η := half_pos (lt_min (a0 _) (b0 _))
  have ea (i) : η<a i := (half_lt_self (lt_min (a0 _) (b0 _))).trans_le ((min_le_left _ _).trans (ai i (Finset.mem_univ i)))
  have eb (j) : η<b j := (half_lt_self (lt_min (a0 _) (b0 _))).trans_le ((min_le_right _ _).trans (bj j (Finset.mem_univ j)))
  have sp := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith only [hπ,Real.pi_pos])
  have c : ∀ᶠ n in atTop,(physical h0 hπ (T n) (p n) (q n)).Controlled η (weightBound θ) := by
    filter_upwards [ht.eventually_ge_atTop (1/(2*sin θ*η)),eventually_all.mpr (fun i=>(pl i).eventually (lt_mem_nhds (mul_lt_mul_of_pos_right (ea i) sp))),eventually_all.mpr (fun j=>(ql j).eventually (lt_mem_nhds (mul_lt_mul_of_pos_right (eb j) sp)))] with n hn L R
    exact physical_control h0 hπ (tp n) e0 hn _ _ (fun i=>(L i).le) (fun j=>(R j).le)
  exact ⟨η,e0,fun i=>(ea i).le,fun j=>(eb j).le,c⟩

/-- The physical, Jacobian-weighted series calculated from the decaying roots
converges to `clockD`, with no fixed-dimension or fixed-model restriction. -/
theorem uniform_clock_limit [Nonempty I] [Nonempty J] {θ : ℝ} (h0 : 0<θ) (hπ : θ<π/2)
    (T : ℕ→ℝ) (tp : ∀ n,0<T n) (ht : Tendsto T atTop atTop) (p : ℕ→I→ℕ) (q : ℕ→J→ℕ) (a α : I→ℝ) (b β : J→ℝ)
    (a0 : ∀ i,0<a i) (b0 : ∀ j,0<b j)
    (pl : ∀ i,Tendsto (fun n=>(p n i:ℝ)/T n) atTop (𝓝 (a i*sin θ))) (pr : ∀ i,Tendsto (fun n=>cis (-2*θ*p n i)) atTop (𝓝 (cis (α i))))
    (ql : ∀ j,Tendsto (fun n=>(q n j:ℝ)/T n) atTop (𝓝 (b j*sin θ))) (qr : ∀ j,Tendsto (fun n=>cis (-2*θ*q n j)) atTop (𝓝 (cis (β j))))
    (M : ℕ→Kernel.Model I J) :
    Tendsto (fun n=>(physical h0 hπ (T n) (p n) (q n)).series (M n)-clockD (M n).trace (M n).F (M n).E a α b β) atTop (𝓝 0) := by
  obtain ⟨η,e0,ea,eb,c⟩ := eventual_control h0 hπ T tp ht p q a b a0 b0 pl ql
  have sp := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith only [hπ,Real.pi_pos]); let X := fun n=>physical h0 hπ (T n) (p n) (q n); let Y := target a α b β
  have cy := ideal_control sp e0 a α b β ea eb
  have cv : Kernel.Converges X Y := by
    intro s s0; exact ⟨tendsto_pi_nhds.mpr (fun i=>coefficient_limit h0 hπ tp ht (pl i) (pr i) s0),tendsto_pi_nhds.mpr (fun j=>coefficient_limit h0 hπ tp ht (ql j) (qr j) s0),jacobian_limit ht h0 hπ _⟩
  have e (n) : Y.series (M n)=clockD (M n).trace (M n).F (M n).E a α b β := by
    rw [clockD_eq_series (M n).trace (M n).cont (M n).norm_trace _ _ _ _ _ _ ea eb (add_pos e0 e0)]
    simp [Kernel.series,Kernel.mode,Y,target,ideal,Kernel.round,roundTrip,endField,term]
  simpa only [←e] using Kernel.uniform_series X Y M e0 c cy cv

end SynchronousBinary.Six.Path.Dispersion
