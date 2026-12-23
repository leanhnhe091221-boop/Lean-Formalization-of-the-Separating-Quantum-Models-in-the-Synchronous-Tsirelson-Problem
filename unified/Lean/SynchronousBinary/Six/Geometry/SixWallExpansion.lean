import SynchronousBinary.Six.Geometry.SixWallSums
import Mathlib.Analysis.Real.Pi.Bounds

/-! A uniform remainder for the Dirichlet wall expansion. The oscillatory
coefficient is the periodic second Bernoulli polynomial. -/
noncomputable section
namespace SynchronousBinary.Six.Walls
open Real
open scoped Real

def bernoulli₂ (s : ℝ) := s^2-s+1/6
def bulk (θ : ℝ) := 2*(sin θ-θ*cos θ)/π

private lemma sin_linear (t : ℝ) (h : |t|≤1) : |sin t-t|≤|t|^3 := by
  have e := Real.sin_bound h
  calc |sin t-t| = |(sin t-(t-t^3/6))-(t^3/6)| := by congr 1; ring
       _ ≤ |sin t-(t-t^3/6)|+|t^3/6| := abs_sub _ _
       _ ≤ |t|^3 := by rw [abs_div,abs_pow,abs_of_pos (by norm_num : 0<(6:ℝ))]; linarith only [e,pow_le_pow_of_le_one (abs_nonneg t) h (show 3≤5 by decide),pow_nonneg (abs_nonneg t) 3]

private lemma sin_half {w : ℝ} (w0 : 0<w) (w1 : w≤1) : w/2≤sin w := by
  have e := Real.sin_bound (by simpa [abs_of_pos w0] using w1 : |w|≤1)
  rw [abs_of_pos w0] at e
  linarith only [(abs_le.mp e).1,pow_le_of_le_one w0.le w1 (show 5≠0 by decide),pow_le_of_le_one w0.le w1 (show 3≠0 by decide),w0]

private lemma sine_ratio {w u : ℝ} (θ : ℝ) (w0 : 0<w) (w1 : w≤1) (hu : |u|≤1) :
    |sin (θ+u*w)/sin w-((sin θ)/w+u*cos θ+w*sin θ*(1/6-u^2/2))|≤12*w^2 := by
  let b : ℝ := 1/6-u^2/2
  have u2 : u^2≤1 := by simpa [←sq_abs] using (pow_le_one₀ (n:=2) (abs_nonneg u) hu)
  have ab : |b|≤1 := by dsimp [b]; rw [abs_le]; constructor <;> linarith only [sq_nonneg u,u2]
  have uw : |u*w|≤w := by rw [abs_mul,abs_of_pos w0]; exact mul_le_of_le_one_left w0.le hu
  have h4 : |cos (u*w)-(1-u^2*w^2/2)|≤w^4 := by
    have e := Real.cos_bound (uw.trans w1); rw [mul_pow] at e
    linarith only [e,pow_le_pow_left₀ (abs_nonneg (u*w)) uw 4,pow_nonneg (abs_nonneg (u*w)) 4]
  have h5 := Real.sin_bound (by simpa [abs_of_pos w0] using w1 : |w|≤1); rw [abs_of_pos w0] at h5
  have factor : |1+b*w^2|≤2 := by
    calc _ ≤ |(1:ℝ)|+|b*w^2| := abs_add_le _ _
         _ ≤ 2 := by rw [abs_one,abs_mul,abs_of_nonneg (sq_nonneg w)]; linarith only [mul_le_of_le_one_left (sq_nonneg w) ab,pow_le_one₀ (n:=2) w0.le w1]
  have cErr : |w*cos (u*w)-sin w*(1+b*w^2)|≤4*w^5 := by
    have id : w*cos (u*w)-sin w*(1+b*w^2) = w*(cos (u*w)-(1-u^2*w^2/2))-(sin w-(w-w^3/6))*(1+b*w^2)+b*w^5/6 := by dsimp [b]; ring
    rw [id]
    calc _ ≤ |w*(cos (u*w)-(1-u^2*w^2/2))-(sin w-(w-w^3/6))*(1+b*w^2)|+|b*w^5/6| := abs_add_le _ _
         _ ≤ (|w*(cos (u*w)-(1-u^2*w^2/2))|+|(sin w-(w-w^3/6))*(1+b*w^2)|)+|b*w^5/6| := by gcongr; exact abs_sub _ _
         _ ≤ 4*w^5 := by
           simp only [abs_div,abs_mul,abs_pow,abs_of_pos (by norm_num : 0<(6:ℝ)),abs_of_pos w0]
           have t := mul_le_mul h5 factor (abs_nonneg _) (by positivity)
           linarith only [mul_le_mul_of_nonneg_left h4 w0.le,t,mul_le_of_le_one_left (pow_nonneg w0.le 5) ab,pow_nonneg w0.le 5]
  have sErr : |w*sin (u*w)-sin w*(u*w)|≤2*w^4 := by
    have a := (sin_linear (u*w) (uw.trans w1)).trans (pow_le_pow_left₀ (abs_nonneg (u*w)) uw 3)
    have d := sin_linear w (by simpa [abs_of_pos w0] using w1); rw [abs_of_pos w0] at d
    rw [show w*sin (u*w)-sin w*(u*w)=w*((sin (u*w)-u*w)-u*(sin w-w)) by ring,abs_mul,abs_of_pos w0]
    have t := abs_sub (sin (u*w)-u*w) (u*(sin w-w)); rw [abs_mul] at t
    have z : |sin (u*w)-u*w-u*(sin w-w)|≤2*w^3 := by linarith only [a,d,t,mul_le_of_le_one_left (abs_nonneg (sin w-w)) hu]
    calc _ ≤ w*(2*w^3) := mul_le_mul_of_nonneg_left z w0.le
         _ = _ := by ring
  have s0 := sin_half w0 w1; have sp : 0<sin w := by linarith
  let g := sin θ*(1+b*w^2)+cos θ*(u*w)
  have id : w*sin (θ+u*w)-sin w*g=sin θ*(w*cos (u*w)-sin w*(1+b*w^2))+cos θ*(w*sin (u*w)-sin w*(u*w)) := by rw [Real.sin_add]; dsimp [g]; ring
  have num : |w*sin (θ+u*w)-sin w*g|≤6*w^4 := by
    rw [id]; refine (abs_add_le _ _).trans ?_; simp only [abs_mul]
    linarith only [mul_le_of_le_one_left (abs_nonneg (w*cos (u*w)-sin w*(1+b*w^2))) (Real.abs_sin_le_one θ),mul_le_of_le_one_left (abs_nonneg (w*sin (u*w)-sin w*(u*w))) (Real.abs_cos_le_one θ),cErr,sErr,pow_le_pow_of_le_one w0.le w1 (show 4≤5 by decide)]
  have eq : sin (θ+u*w)/sin w-((sin θ)/w+u*cos θ+w*sin θ*(1/6-u^2/2))=(w*sin (θ+u*w)-sin w*g)/(w*sin w) := by dsimp [g,b]; field_simp; ring
  rw [eq,abs_div,abs_of_pos (mul_pos w0 sp),div_le_iff₀ (mul_pos w0 sp)]
  linarith only [num,mul_le_mul_of_nonneg_left s0 (by positivity : 0≤12*w^3)]

/-- Explicit `O(n⁻²)` remainder, valid uniformly in the cutoff and its
fractional part. The trace equals the matrix positive-part trace by `wall_trace`. -/
theorem wall_expansion {n : ℕ} (hn : 2≤n) {θ : ℝ} (t0 : 0≤θ) (tπ : θ<π) :
    |wall n θ-(bulk θ*n-(1-cos θ)-π*sin θ/(n:ℝ)*bernoulli₂ (Int.fract (cut n θ)))|≤12*(halfStep n)^2 := by
  let w := halfStep n; let x := cut n θ; let s := Int.fract x
  have n0 : 0<n := by omega
  have np : 0<(n:ℝ) := by exact_mod_cast n0
  have wp := (halfStep_range n0).1
  have w1 : w≤1 := by
    dsimp [w,halfStep]; rw [div_le_iff₀ (by positivity)]
    have hn' : (2:ℝ)≤n := by exact_mod_cast hn
    linarith only [Real.pi_lt_four,hn']
  have u : |1-2*s|≤1 := by rw [abs_le]; constructor <;> linarith only [Int.fract_nonneg x,Int.fract_lt_one x]
  have x0 : 0≤x := by dsimp [x,cut]; positivity
  have fx : s=x-⌊x⌋₊ := by dsimp [s]; rw [Int.fract,←Int.natCast_floor_eq_floor x0,Int.cast_natCast]
  have id : bulk θ*n-(1-cos θ)-π*sin θ/(n:ℝ)*bernoulli₂ s+1+2*⌊x⌋₊*cos θ=sin θ/w+(1-2*s)*cos θ+w*sin θ*(1/6-(1-2*s)^2/2) := by
    rw [fx]; dsimp [bulk,w,x,cut,halfStep,bernoulli₂]; field_simp; ring
  have e := sine_ratio θ wp w1 u
  rw [wall_exact n0 t0 tπ]; change |sin (θ+(1-2*s)*w)/sin w-1-2*⌊x⌋₊*cos θ-_|≤_
  convert e using 2; linarith only [id]

end SynchronousBinary.Six.Walls
