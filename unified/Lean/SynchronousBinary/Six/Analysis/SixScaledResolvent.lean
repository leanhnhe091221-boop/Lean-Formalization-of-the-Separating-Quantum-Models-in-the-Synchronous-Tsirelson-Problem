import SynchronousBinary.Six.Pencils.SixResolventBranch
import SynchronousBinary.Six.Clocks.SixClockSeries

/-! Scaling of both the complex powers and the Jacobian on the imaginary
axis. The complex phases converge on the unit circle; no converging lift of
an unbounded real argument is used. -/
noncomputable section
namespace SynchronousBinary.Six.Path.Dispersion
open Real Filter Set ClockIntegral
open scoped Real Topology

def parameter (θ T s : ℝ) := s/(2*sin θ*T)
def jacobian (θ T s : ℝ) := speed θ (parameter θ T s)/(2*sin θ)
def coefficient (θ T : ℝ) (p : ℕ) (s : ℝ) := (root θ (parameter θ T s))^(2*p)
def ideal (a α s : ℝ) := Complex.exp (((-a*s:ℝ):ℂ)+(α:ℂ)*Complex.I)

lemma continuous_angle (θ : ℝ) : Continuous (angle θ) := Real.continuous_arccos.comp (continuous_const.div Real.continuous_cosh (fun _=>(Real.cosh_pos _).ne'))
lemma continuous_speed {θ : ℝ} (t0 : 0<θ) (tπ : θ<π/2) : Continuous (speed θ) := by
  have nz (t : ℝ) : sin (angle θ t)≠0 := ((Real.sin_pos_of_pos_of_lt_pi t0 (by linarith only [tπ,Real.pi_pos])).trans_le (sin_lower t0 tπ t)).ne'
  have ca := continuous_angle θ
  have c : Continuous (angularSpeed θ) := (continuous_const.mul Real.continuous_sinh).div ((Real.continuous_cosh.pow 2).mul (Real.continuous_sin.comp ca)) (fun t=>mul_ne_zero (pow_ne_zero _ (Real.cosh_pos _).ne') (nz t))
  exact continuous_const.mul ((Real.continuous_cosh.mul (Real.continuous_sin.comp ca)).add ((Real.continuous_sinh.mul (Real.continuous_cos.comp ca)).mul c))
lemma continuous_coefficient (θ T : ℝ) (p : ℕ) : Continuous (coefficient θ T p) := by
  have ca := continuous_angle θ; unfold coefficient root parameter; fun_prop
lemma continuous_jacobian {θ : ℝ} (t0 : 0<θ) (tπ : θ<π/2) (T : ℝ) : Continuous (jacobian θ T) :=
  ((continuous_speed t0 tπ).comp (continuous_id.div_const _)).div_const _

lemma parameter_limit {ι : Type*} {l : Filter ι} {T : ι→ℝ} (ht : Tendsto T l atTop) (θ s : ℝ) : Tendsto (fun k=>parameter θ (T k) s) l (𝓝 0) := by
  simpa only [parameter,div_div] using ht.const_div_atTop (s/(2*sin θ))
lemma jacobian_limit {ι : Type*} {l : Filter ι} {T : ι→ℝ} (ht : Tendsto T l atTop) {θ : ℝ} (t0 : 0<θ) (tπ : θ<π/2) (s : ℝ) :
    Tendsto (fun k=>jacobian θ (T k) s) l (𝓝 1) := by
  have sp := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith only [tπ,Real.pi_pos]); have nz : 2*sin θ≠0 := by positivity
  simpa only [Function.comp_def,speed_zero t0 tπ,div_self nz,jacobian] using (((continuous_speed t0 tπ).continuousAt.tendsto.comp (parameter_limit ht θ s)).div_const (2*sin θ))

lemma coefficient_norm (θ T : ℝ) (p : ℕ) (s : ℝ) : ‖coefficient θ T p s‖=exp (-2*p*parameter θ T s) := by
  rw [coefficient,norm_pow,norm_root,←Real.exp_nat_mul]; congr 1; push_cast; ring

private lemma product_limit {ι : Type*} {l : Filter ι} {T : ι→ℝ} {p : ι→ℕ} {a θ : ℝ} (sp : 0<sin θ)
    (len : Tendsto (fun k=>(p k:ℝ)/T k) l (𝓝 (a*sin θ))) (s : ℝ) :
    Tendsto (fun k=>(p k:ℝ)*parameter θ (T k) s) l (𝓝 (a*s/2)) := by
  have h := len.mul_const (s/(2*sin θ)); have id : (a*sin θ)*(s/(2*sin θ))=a*s/2 := by field_simp
  rw [id] at h; apply h.congr; intro k; dsimp [parameter]; ring

/-- The branch power tends to the required coefficient `exp(-a s+i α)`.
Only the physical phase, and not `θ p` in ℝ, is assumed to converge. -/
theorem coefficient_limit {ι : Type*} {l : Filter ι} {T : ι→ℝ} {p : ι→ℕ} {θ a α : ℝ}
    (t0 : 0<θ) (tπ : θ<π/2) (tp : ∀ k,0<T k) (ht : Tendsto T l atTop)
    (len : Tendsto (fun k=>(p k:ℝ)/T k) l (𝓝 (a*sin θ))) (ph : Tendsto (fun k=>cis (-2*θ*p k)) l (𝓝 (cis α)))
    {s : ℝ} (s0 : 0<s) : Tendsto (fun k=>coefficient θ (T k) (p k) s) l (𝓝 (ideal a α s)) := by
  have sp := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith only [tπ,Real.pi_pos]); let t := fun k=>parameter θ (T k) s
  have tp' (k) : 0<t k := by dsimp [t,parameter]; positivity [tp k]
  have tend := tendsto_nhdsWithin_iff.mpr ⟨parameter_limit ht θ s,Eventually.of_forall (fun k=>tp' k)⟩
  have deriv : HasDerivAt (angle θ) 0 0 := by simpa [angularSpeed] using angle_deriv t0 tπ 0
  have slope : Tendsto (fun k=>(t k)⁻¹*(angle θ (t k)-θ)) l (𝓝 0) := by simpa only [Function.comp_def,zero_add,smul_eq_mul,angle_zero t0 tπ] using deriv.tendsto_slope_zero_right.comp tend
  have prod := product_limit sp len s
  have correction := (prod.mul slope).const_mul (-2)
  have cc : Tendsto (fun k=>-2*(p k:ℝ)*(angle θ (t k)-θ)) l (𝓝 0) := by
    simp only [mul_zero] at correction; apply correction.congr; intro k; change -2*((p k*t k)*((t k)⁻¹*_))=_; field_simp [(tp' k).ne']
  have rad := prod.const_mul (-2); have limit_r : Tendsto (fun k=>-2*((p k:ℝ)*t k)) l (𝓝 (-a*s)) := by simpa only [show -2*(a*s/2)= -a*s by ring] using rad
  have amp := (Complex.continuous_exp.comp Complex.continuous_ofReal).continuousAt.tendsto.comp limit_r
  have cp : Continuous cis := by unfold cis; fun_prop
  have side := (cp.continuousAt.tendsto.comp cc).mul ph
  have id (k) : coefficient θ (T k) (p k) s=Complex.exp ((-2*((p k:ℝ)*t k):ℝ):ℂ)*(cis (-2*(p k:ℝ)*(angle θ (t k)-θ))*cis (-2*θ*p k)) := by
    rw [coefficient,root,←Complex.exp_nat_mul,cis,cis,←Complex.exp_add,←Complex.exp_add]; apply congrArg Complex.exp; push_cast; dsimp [t]; ring
  simp only [Function.comp_def,cis_zero,one_mul] at amp side
  rw [show ideal a α s=Complex.exp ((-a*s:ℝ):ℂ)*cis α from Complex.exp_add ..]; simpa only [id] using amp.mul side

end SynchronousBinary.Six.Path.Dispersion
