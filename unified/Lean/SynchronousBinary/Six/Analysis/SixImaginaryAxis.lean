import SynchronousBinary.Six.Pencils.SixResolventScaling

/-! The height map is a bijection on the positive half-line. A genuine
change of variables, including the Jacobian, relates the scaled series to
the original resolvent interaction integral in `dy`. -/
noncomputable section
namespace SynchronousBinary.Six.Path.Dispersion
open Real Filter Set MeasureTheory ClockIntegral
open scoped Real Topology Classical

lemma height_mono {θ : ℝ} (h0 : 0<θ) (hπ : θ<π/2) : StrictMonoOn (height θ) (Ici 0) := by
  have cont : Continuous (height θ) := continuous_iff_continuousAt.mpr (fun t=>(height_deriv h0 hπ t).continuousAt)
  apply strictMonoOn_of_deriv_pos (convex_Ici _) cont.continuousOn; intro t ht; rw [interior_Ici] at ht
  rw [(height_deriv h0 hπ t).deriv]; exact (speed_bound h0 hπ (mem_Ioi.mp ht).le).1
lemma height_top {θ : ℝ} (h0 : 0<θ) (hπ : θ<π/2) : Tendsto (height θ) atTop atTop := by
  have sp := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith only [Real.pi_pos,hπ])
  refine tendsto_atTop_mono' atTop (f₁:=fun x : ℝ=>(2*sin θ)*x) ?_ (tendsto_id.const_mul_atTop (mul_pos zero_lt_two sp))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have eq := mul_le_mul (Real.self_le_sinh_iff.mpr ht) (sin_lower h0 hπ t) sp.le (Real.sinh_nonneg_iff.mpr ht)
  dsimp [height]; linarith only [eq]
lemma height_onto {θ : ℝ} (h0 : 0<θ) (hπ : θ<π/2) : height θ '' Ioi 0=Ioi 0 := by
  have ct : Continuous (height θ) := continuous_iff_continuousAt.mpr (fun t=>(height_deriv h0 hπ t).continuousAt)
  simpa [height] using ct.continuousOn.image_Ioi_of_strictMonoOn (height_mono h0 hπ) (height_top h0 hπ)

def decay (θ y : ℝ) := if h : ∃ t : ℝ,0<t ∧ height θ t=y then h.choose else 0
lemma decay_height {θ t : ℝ} (h0 : 0<θ) (hπ : θ<π/2) (ht : 0<t) : decay θ (height θ t)=t := by
  have e : ∃ v,0<v ∧ height θ v=height θ t := ⟨t,ht,rfl⟩; rw [decay,dif_pos e]
  exact (height_mono h0 hπ).injOn e.choose_spec.1.le ht.le e.choose_spec.2
lemma decay_spec {θ y : ℝ} (h0 : 0<θ) (hπ : θ<π/2) (hy : 0<y) : 0<decay θ y ∧ height θ (decay θ y)=y := by
  obtain ⟨v,hv,e⟩ := (show y∈height θ '' Ioi 0 by rw [height_onto h0 hπ]; exact hy)
  rw [←e,decay_height h0 hπ hv]; exact ⟨hv,rfl⟩

def zeta (θ y : ℝ) := root θ (decay θ y)
theorem zeta_spec {θ y : ℝ} (h0 : 0<θ) (hπ : θ<π/2) (hy : 0<y) :
    zeta θ y≠0 ∧ ‖zeta θ y‖<1 ∧ zeta θ y+(zeta θ y)⁻¹=(2*cos θ:ℝ)+(y:ℂ)*Complex.I := by
  obtain ⟨d0,de⟩ := decay_spec h0 hπ hy
  refine ⟨Complex.exp_ne_zero _,by rw [zeta,norm_root]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr d0),?_⟩
  rw [zeta,root_equation h0 hπ,de]

def axisRound {I J : Type} [Fintype I] [Fintype J] (θ : ℝ) (p : I→ℕ) (q : J→ℕ) (M : Kernel.Model I J) (y : ℝ) :=
  diagonalField M.F (fun i=>(zeta θ y)^(2*p i))*diagonalField M.E (fun j=>(zeta θ y)^(2*q j))
def interaction {I J : Type} [Fintype I] [Fintype J] (θ : ℝ) (p : I→ℕ) (q : J→ℕ) (M : Kernel.Model I J) :=
  -(∫ y in Ioi 0,∑' n : ℕ,term M.trace (axisRound θ p q M) n y)

variable {I J : Type} [Fintype I] [Fintype J]
/-- The unscaled imaginary-axis integral is independent of the coordinate
chosen to parametrize its upper half-line. The common factor is `T`, not
`T/(2 sin θ)` or `T²`. -/
theorem series_eq_scaled_integral {θ T η C : ℝ} (h0 : 0<θ) (hπ : θ<π/2) (T0 : 0<T) (e0 : 0<η)
    (p : I→ℕ) (q : J→ℕ) (M : Kernel.Model I J) (ctrl : (physical h0 hπ T p q).Controlled η C) :
    (physical h0 hπ T p q).series M=T*interaction θ p q M := by
  let K := physical h0 hπ T p q; let g := fun y : ℝ=>∑' n : ℕ,term M.trace (axisRound θ p q M) n y
  let d := 2*sin θ*T; have sp := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith only [Real.pi_pos,hπ]); have dp : 0<d := by dsimp [d]; positivity
  let f := fun s : ℝ=>height θ (s/d)
  have ds (s : ℝ) : HasDerivAt f (speed θ (s/d)/d) s := by
    have h := (height_deriv h0 hπ (s/d)).comp s ((hasDerivAt_id s).div_const d); simpa only [id_eq,Function.comp_def,mul_one_div] using h
  have image : f '' Ioi 0=Ioi 0 := by
    ext y; constructor
    · rintro ⟨s,hs,rfl⟩; dsimp [f,height]; have h := (height_mono h0 hπ) (show (0:ℝ)∈Ici 0 from (le_refl (0:ℝ))) (show s/d∈Ici 0 from (div_pos hs dp).le) (div_pos hs dp)
      simpa [height] using h
    · intro hy; obtain ⟨t,ht,e⟩ := (show y∈height θ '' Ioi 0 by rw [height_onto h0 hπ]; exact hy); exact ⟨t*d,mul_pos ht dp,by dsimp [f]; rwa [mul_div_cancel_right₀ _ dp.ne']⟩
  have inj : InjOn f (Ioi 0) := by intro s hs t ht eq; exact (div_left_inj' dp.ne').mp ((height_mono h0 hπ).injOn (div_pos hs dp).le (div_pos ht dp).le eq)
  have changevar := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun s _=>(ds s).hasDerivWithinAt) inj g
  rw [image] at changevar
  have eval (s : ℝ) (hs : 0<s) : K.round M s=axisRound θ p q M (f s) := by dsimp only [K,Kernel.round,physical,axisRound,zeta,coefficient,parameter,f]; rw [decay_height h0 hπ (div_pos hs dp)]
  have wgt (s : ℝ) : K.weight s=T*(speed θ (s/d)/d) := by change speed θ (s/d)/(2*sin θ)=_; dsimp [d]; field_simp
  change -(∑' n : ℕ,∫ s in Ioi 0,K.mode M n s)=T*(-(∫ y in Ioi 0,g y))
  rw [(K.mode_integrals M e0 ctrl).tsum_eq,changevar,mul_neg,←integral_const_mul]; apply congrArg Neg.neg; apply setIntegral_congr_fun measurableSet_Ioi; intro s hs
  have ep := (speed_bound h0 hπ (div_pos (mem_Ioi.mp hs) dp).le).1
  simp only [Kernel.mode,term,eval _ hs,tsum_mul_left,wgt,abs_of_pos (div_pos ep dp),smul_eq_mul,g]; rw [mul_assoc]

/-- In the original integration coordinate `y`, the second scaling limit
holds uniformly across all choices of tracial algebras and projections. -/
theorem interaction_limit [Nonempty I] [Nonempty J] {θ : ℝ} (h0 : 0<θ) (hπ : θ<π/2)
    (T : ℕ→ℝ) (tp : ∀ n,0<T n) (ht : Tendsto T atTop atTop) (p : ℕ→I→ℕ) (q : ℕ→J→ℕ) (a α : I→ℝ) (b β : J→ℝ)
    (a0 : ∀ i,0<a i) (b0 : ∀ j,0<b j)
    (pl : ∀ i,Tendsto (fun n=>(p n i:ℝ)/T n) atTop (𝓝 (a i*sin θ))) (pr : ∀ i,Tendsto (fun n=>cis (-2*θ*p n i)) atTop (𝓝 (cis (α i))))
    (ql : ∀ j,Tendsto (fun n=>(q n j:ℝ)/T n) atTop (𝓝 (b j*sin θ))) (qr : ∀ j,Tendsto (fun n=>cis (-2*θ*q n j)) atTop (𝓝 (cis (β j))))
    (M : ℕ→Kernel.Model I J) : Tendsto (fun n=>T n*interaction θ (p n) (q n) (M n)-clockD (M n).trace (M n).F (M n).E a α b β) atTop (𝓝 0) := by
  obtain ⟨η,e0,_,_,c⟩ := eventual_control h0 hπ T tp ht p q a b a0 b0 pl ql
  apply (uniform_clock_limit h0 hπ T tp ht p q a α b β a0 b0 pl pr ql qr M).congr'
  filter_upwards [c] with n hn; rw [series_eq_scaled_integral h0 hπ (tp n) e0 (p n) (q n) (M n) hn]

end SynchronousBinary.Six.Path.Dispersion
