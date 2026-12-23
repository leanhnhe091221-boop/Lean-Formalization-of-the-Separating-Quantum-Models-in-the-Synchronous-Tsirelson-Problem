import SynchronousBinary.Six.Analysis.SixMarginalDistances
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! Free-path resolvent on the imaginary axis. We parametrize by minus the
logarithm of the modulus of the decaying root. This removes the need for a
complex square-root branch choice when passing to the scaling limit. -/
noncomputable section
namespace SynchronousBinary.Six.Path.Dispersion
open Real Filter Set
open scoped Real Topology

def angle (θ t : ℝ) := arccos (cos θ/cosh t)
def angularSpeed (θ t : ℝ) := cos θ*sinh t/(cosh t^2*sin (angle θ t))
def height (θ t : ℝ) := 2*sinh t*sin (angle θ t)
def speed (θ t : ℝ) := 2*(cosh t*sin (angle θ t)+sinh t*cos (angle θ t)*angularSpeed θ t)
def root (θ t : ℝ) := Complex.exp (-(t:ℂ)-(angle θ t:ℂ)*Complex.I)

private lemma ratio {θ : ℝ} (t0 : 0<θ) (tπ : θ<π/2) (t : ℝ) : 0<cos θ/cosh t ∧ cos θ/cosh t<1 := by
  have c0 := Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos,t0],tπ⟩
  have c1 := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ)) (show θ≤π by linarith only [tπ,Real.pi_pos]) t0
  rw [Real.cos_zero] at c1
  exact ⟨div_pos c0 (Real.cosh_pos _),(div_lt_one (Real.cosh_pos _)).mpr (c1.trans_le (Real.one_le_cosh _))⟩

lemma angle_zero {θ : ℝ} (t0 : 0<θ) (tπ : θ<π/2) : angle θ 0=θ := by simp [angle,Real.arccos_cos t0.le (by linarith only [tπ,Real.pi_pos] : θ≤π)]
lemma cosine {θ : ℝ} (t0 : 0<θ) (tπ : θ<π/2) (t : ℝ) : cos (angle θ t)=cos θ/cosh t :=
  Real.cos_arccos (by linarith only [(ratio t0 tπ t).1]) (ratio t0 tπ t).2.le

lemma sin_lower {θ : ℝ} (t0 : 0<θ) (tπ : θ<π/2) (t : ℝ) : sin θ≤sin (angle θ t) := by
  have h0 := (ratio t0 tπ t).1.le; have c0 : 0≤cos θ := (Real.cos_pos_of_mem_Ioo ⟨by linarith only [t0,Real.pi_pos],tπ⟩).le
  have le : cos θ/cosh t≤cos θ := div_le_self c0 (Real.one_le_cosh t)
  rw [angle,Real.sin_arccos,Real.le_sqrt (Real.sin_pos_of_pos_of_lt_pi t0 (by linarith only [tπ,Real.pi_pos])).le]
  all_goals nlinarith only [Real.sin_sq_add_cos_sq θ,pow_le_pow_left₀ h0 le 2,pow_le_one₀ (n:=2) h0 (ratio t0 tπ t).2.le]

lemma angle_deriv {θ : ℝ} (t0 : 0<θ) (tπ : θ<π/2) (t : ℝ) : HasDerivAt (angle θ) (angularSpeed θ t) t := by
  let q := cos θ/cosh t
  have r := ratio t0 tπ t
  have h := (Real.hasDerivAt_arccos (x:=q) (by dsimp [q]; linarith only [r.1]) r.2.ne).comp t ((hasDerivAt_const t (cos θ)).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne')
  change HasDerivAt (Real.arccos ∘ (fun y=>cos θ/cosh y)) _ t
  rw [show angularSpeed θ t= -(1/√(1-q^2))*((0*cosh t-cos θ*sinh t)/cosh t^2) by dsimp [angularSpeed,angle,q]; rw [Real.sin_arccos]; ring]
  exact h

lemma height_deriv {θ : ℝ} (t0 : 0<θ) (tπ : θ<π/2) (t : ℝ) : HasDerivAt (height θ) (speed θ t) t := by
  have h := ((Real.hasDerivAt_sinh t).mul ((Real.hasDerivAt_sin (angle θ t)).comp t (angle_deriv t0 tπ t))).const_mul 2
  have eq : height θ=fun y=>2*(sinh y*sin (angle θ y)) := by funext y; dsimp [height]; ring
  rw [eq]; simpa only [speed,Pi.mul_apply,Function.comp_apply,mul_assoc] using h

lemma speed_zero {θ : ℝ} (t0 : 0<θ) (tπ : θ<π/2) : speed θ 0=2*sin θ := by simp [speed,angle_zero t0 tπ]

lemma speed_bound {θ : ℝ} (t0 : 0<θ) (tπ : θ<π/2) {t : ℝ} (ht : 0≤t) :
    0<speed θ t ∧ speed θ t≤2*(1+(sin θ)⁻¹)*exp t := by
  have sp := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith only [Real.pi_pos,tπ]); have ph0 := sp.trans_le (sin_lower t0 tπ t)
  have sh := Real.sinh_nonneg_iff.mpr ht; have ch := Real.cosh_pos t
  have sc : sinh t≤cosh t := by rw [Real.sinh_eq,Real.cosh_eq]; linarith only [Real.exp_pos (-t)]
  have co : 0<cos (angle θ t) := cosine t0 tπ t ▸ (ratio t0 tπ t).1
  have cq0 := Real.cos_pos_of_mem_Ioo ⟨by linarith only [t0,Real.pi_pos],tπ⟩
  have dp : 0≤angularSpeed θ t := div_nonneg (mul_nonneg cq0.le sh) (mul_nonneg (sq_nonneg _) ph0.le)
  have maxp : angularSpeed θ t≤(sin θ)⁻¹ := by
    rw [angularSpeed,div_le_iff₀ (mul_pos (sq_pos_of_pos ch) ph0)]
    have a := mul_le_of_le_one_left sh (Real.cos_le_one θ)
    have b : cosh t≤cosh t^2 := by nlinarith only [mul_le_mul_of_nonneg_left (Real.one_le_cosh t) ch.le]
    have d := mul_le_mul_of_nonneg_left (sin_lower t0 tπ t) (sq_nonneg (cosh t))
    exact (a.trans (sc.trans b)).trans (by rw [←div_eq_inv_mul,le_div_iff₀ sp]; exact d)
  have h0 : cosh t≤exp t := by rw [←Real.cosh_add_sinh]; linarith only [sh]
  have le1 := mul_le_of_le_one_right ch.le (Real.sin_le_one (angle θ t))
  have le2 := mul_le_mul (mul_le_of_le_one_right sh (Real.cos_le_one (angle θ t))) maxp dp sh
  constructor
  · dsimp [speed]; positivity
  · dsimp [speed]; linarith only [le1,le2,h0,mul_le_mul_of_nonneg_right (sc.trans h0) (inv_nonneg.mpr sp.le)]

@[simp] lemma norm_root (θ t : ℝ) : ‖root θ t‖=exp (-t) := by simp [root,Complex.norm_exp]

/-- The chosen root has the correct imaginary sign, not its conjugate. -/
theorem root_equation {θ : ℝ} (t0 : 0<θ) (tπ : θ<π/2) (t : ℝ) :
    root θ t+(root θ t)⁻¹=(2*cos θ:ℝ)+(height θ t:ℝ)*Complex.I := by
  let v := angle θ t
  have e (s b : ℝ) : Complex.exp ((s:ℂ)+(b:ℂ)*Complex.I)=(exp s:ℝ)*((cos b:ℝ)+(sin b:ℝ)*Complex.I) := by rw [Complex.exp_add,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin,Complex.ofReal_exp]
  have form : root θ t=Complex.exp ((-t:ℝ)+(-v:ℝ)*Complex.I) := by simp [root,v,sub_eq_add_neg]
  rw [form,←Complex.exp_neg,show -(((-t:ℝ):ℂ)+((-v:ℝ):ℂ)*Complex.I)=(t:ℂ)+(v:ℂ)*Complex.I by push_cast; ring,e,e]
  have real := (eq_div_iff (Real.cosh_pos t).ne').mp (cosine t0 tπ t)
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Real.cos_neg,Real.sin_neg,mul_zero,mul_one,zero_mul,add_zero,zero_add,sub_zero]
  · rw [Real.cosh_eq] at real; change _*cos (angle θ t)+_*cos (angle θ t)=_; linarith only [real]
  · dsimp [height,v]; rw [Real.sinh_eq]; ring

end SynchronousBinary.Six.Path.Dispersion
