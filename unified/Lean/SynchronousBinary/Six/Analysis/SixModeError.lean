import SynchronousBinary.Six.Analysis.SixProductPhase
import SynchronousBinary.Six.Analysis.SixLengthMoments
import SynchronousBinary.Six.Analysis.SixPacketResolvent
import SynchronousBinary.Six.Analysis.SixIntegratedModes

/-! A summable bound for the error of each *integrated* power. The small
parameter is written ε=s³ (h=s⁶). This removes fractional powers of the
small parameter, but does not impose a relation on either resolution. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.ClockIntegral
open Real MeasureTheory
open scoped Topology ComplexOrder CStarAlgebra
variable {A : Type*} [CStarAlgebra A] {I J : Type} [Fintype I] [Fintype J]

def growth (n : ℕ) : ℝ := (n:ℝ)^((2:ℝ)/3)
lemma growth_one {n : ℕ} (hn : 0<n) : 1 ≤ growth n := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

/-- Interpolate the uniform bound and the telescoping bound. The factor growing
with n is strictly sublinear, leaving a summable majorant after division by n². -/
private lemma interpolate {n : ℕ} {s y C B : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (small : y ≤ (n:ℝ)*s^3*B*C) (large : y ≤ 2*C) : y ≤ (2+B)*C*growth n*s^2 := by
  let z := (n:ℝ)*s^3
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have c0 : 0 ≤ (2+B)*C := by positivity
  have bd : y ≤ ((2+B)*C)*min 1 z := by
    by_cases hz1 : z ≤ 1
    · rw [min_eq_right hz1]; exact small.trans (by dsimp [z]; nlinarith only [mul_nonneg hz hc])
    · rw [min_eq_left (le_of_not_ge hz1),mul_one]; exact large.trans (by nlinarith only [mul_nonneg hb hc])
  have root : min 1 z ≤ z^((2:ℝ)/3) := by
    rcases le_or_gt 1 z with h|h
    · rw [min_eq_left h]; exact Real.one_le_rpow h (by norm_num)
    · rw [min_eq_right h.le]; rcases hz.eq_or_lt with eq | pos
      · rw [← eq,Real.zero_rpow (by norm_num)]
      · calc z = z^(1:ℝ) := (Real.rpow_one _).symm
             _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge pos h.le (by norm_num)
  have e : z^((2:ℝ)/3)=growth n*s^2 := by
    dsimp only [z]; rw [Real.mul_rpow (Nat.cast_nonneg n) (pow_nonneg hs 3),← Real.rpow_natCast_mul hs]
    norm_num [growth]
  exact bd.trans ((mul_le_mul_of_nonneg_left root c0).trans_eq (by rw [e]; ring))

private lemma pow_dist [Nontrivial A] (U V : A) (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) (n : ℕ) :
    ‖U^n-V^n‖ ≤ n*‖U-V‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have pV : ‖V^n‖ ≤ 1 := (norm_pow_le V n).trans (pow_le_one₀ (norm_nonneg _) hv)
    rw [pow_succ,pow_succ,show U^n*U-V^n*V=(U^n-V^n)*U+V^n*(U-V) by noncomm_ring]
    calc _ ≤ ‖U^n-V^n‖*‖U‖+‖V^n‖*‖U-V‖ := (norm_add_le ..).trans (add_le_add (norm_mul_le ..) (norm_mul_le ..))
         _ ≤ (n:ℝ)*‖U-V‖*1+1*‖U-V‖ := add_le_add (mul_le_mul ih hu (norm_nonneg _) (by positivity))
                 (mul_le_mul_of_nonneg_right pV (norm_nonneg _))
         _ = _ := by push_cast; ring

/-- The k=1,2 coefficient corrections cost O(s⁴ n^(2/3)); the same bound holds
at any k after multiplication by the k-th power of the length bound. -/
private theorem phase_moment_dist [Nontrivial A] (F : Resolution I A) (E : Resolution J A)
    (a x : I → ℝ) (b y : J → ℝ) {s : ℝ} (hs : 0 ≤ s) (k n : ℕ) (hn : 0<n) :
    ‖((PairPacket F E a x b y (s^6)).average n).moment k-((PairPacket F E a x b y 0).average n).moment k‖ ≤
      (2+lengthBound x y)*(lengthBound a b)^k*growth n*s^4 := by
  let h := s^6
  let L := lengthBound a b; let B := lengthBound x y
  have l0 := lengthBound_nonneg a b; have b0 := lengthBound_nonneg x y
  have l := pair_control F E a x b y h
  have r := pair_control F E a x b y 0
  have close := (pair_close F E a x b y h).average l r hn (mul_nonneg (abs_nonneg _) b0)
  have hu := (l.average hn).2.2 k
  have hv := (r.average hn).2.2 k
  have e : (s^2)^2=s^4 := by ring
  rw [← e]
  apply interpolate (sq_nonneg s) (pow_nonneg l0 _) b0
  · have hh : |h| = (s^2)^3 := by rw [abs_of_nonneg (pow_nonneg hs 6)]; ring
    exact (close k).trans_eq (by rw [hh]; ring)
  · exact (norm_sub_le ..).trans (by linarith only [hu,hv])

private theorem phase_product_dist [Nontrivial A] (F : Resolution I A) (E : Resolution J A)
    (x : I → ℝ) (y : J → ℝ) {s : ℝ} (hs : 0 ≤ s) (small : s^6*lengthBound x y ≤ 1) (n : ℕ) :
    ‖(endPhase F x (s^6)*endPhase E y (s^6))^n-(phase (pvmField F x+pvmField E y) (s^6))^n‖ ≤
      (2+4*(lengthBound x y)^2)*growth n*s^8 := by
  let U := endPhase F x (s^6)*endPhase E y (s^6)
  let V := phase (pvmField F x+pvmField E y) (s^6)
  have hu : ‖U‖ ≤ 1 := by
    apply (norm_mul_le ..).trans
    simpa only [one_mul] using mul_le_mul (endPhase_norm F x _) (endPhase_norm E y _) (norm_nonneg _) zero_le_one
  have hv : ‖V‖ ≤ 1 := phase_norm _ _
  have ah : |s^6| = s^6 := abs_of_nonneg (pow_nonneg hs 6)
  have delta := product_phase_error F E x y (s^6) (by rwa [ah])
  rw [ah] at delta
  have b1 := (pow_dist U V hu hv n).trans (mul_le_mul_of_nonneg_left delta (Nat.cast_nonneg _))
  have b2 : ‖U^n-V^n‖ ≤ 2 := by
    apply (norm_sub_le ..).trans
    have l := (norm_pow_le U n).trans (pow_le_one₀ (norm_nonneg _) hu)
    have r := (norm_pow_le V n).trans (pow_le_one₀ (norm_nonneg _) hv)
    linarith
  have bound := interpolate (n := n) (pow_nonneg hs 4) (zero_le_one : (0:ℝ)≤1) (by positivity : 0≤4*(lengthBound x y)^2)
    (b1.trans_eq (by ring)) (by simpa only [mul_one] using b2)
  simpa only [mul_one,show (s^4)^2=s^8 by ring] using bound

def modeConstant (L B : ℝ) := 2*L^3+(2+4*B^2)+(2+B)*L+(2+B)*L^2

/-- Uniform operator- and trace-level comparison with a single phase of X+Y,
retaining both length corrections with their signs. -/
theorem mode_error [Nontrivial A] (τ : A →ₗ[ℝ] ℝ) (tr : ∀ a b,τ (a*b)=τ (b*a)) (starτ : ∀ a,τ (star a)=τ a)
    (normτ : ∀ a, |τ a| ≤ ‖a‖) (F : Resolution I A) (E : Resolution J A) (a x : I → ℝ) (b y : J → ℝ)
    {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hL : s^3*lengthBound a b ≤ 1) (hB : s^6*lengthBound x y ≤ 1)
    (n : ℕ) (hn : 0<n) :
    let H := pvmField F x+pvmField E y
    let D := pvmField F a-pvmField E b
    let P := (PairPacket F E a x b y (s^6)).average n
    |τ (P.eval (fun d => (1+(s^3/2)*d)⁻¹)) - (τ (cfc (fun z : ℝ => Real.cos ((n:ℝ)*(s^6*z))) H) -
      (s^3/2)*τ D + (s^3/2)^2*τ (D^2))| ≤ modeConstant (lengthBound a b) (lengthBound x y)*growth n*s^7 := by
  let L := lengthBound a b; let B := lengthBound x y
  let P := (PairPacket F E a x b y (s^6)).average n
  let Q := (PairPacket F E a x b y 0).average n
  let H := pvmField F x+pvmField E y; let D := pvmField F a-pvmField E b
  let r := s^3/2
  have l0 : 0 ≤ L := lengthBound_nonneg _ _
  have b0 : 0 ≤ B := lengthBound_nonneg _ _
  have r0 : 0 ≤ r := by dsimp [r]; positivity
  have rem := (normτ _).trans (Packet.resolvent_second_order P ((pair_control F E a x b y _).average hn)
    (r := r) (by rw [abs_of_nonneg r0]; dsimp [r]; linarith only [hL]))
  simp only [map_sub,map_add,map_smul,smul_eq_mul,abs_of_nonneg r0] at rem
  have g1 := growth_one hn
  have shift (k : ℕ) : |τ (P.moment k)-τ (Q.moment k)| ≤ (2+B)*L^k*growth n*s^4 := by
    rw [← map_sub]; exact (normτ _).trans (phase_moment_dist F E a x b y h0 k n hn)
  have phase0 : |τ (P.moment 0)-τ ((phase H (s^6))^n)| ≤ (2+4*B^2)*growth n*s^8 := by
    rw [← map_sub]; apply (normτ _).trans
    simpa only [P,averaged_phase,endPhase,H,B] using phase_product_dist F E x y h0 hB n
  have eqPhase := trace_phase_pow τ starτ H ((pvmField_selfAdjoint _ _).add (pvmField_selfAdjoint _ _)) (s^6) n
  have length := averaged_length_moments τ tr F E a x b y hn
  change Q.moment 1=D ∧ τ (Q.moment 2)=τ (D^2) at length
  have z := shift 1; have zz := shift 2
  rw [length.1,pow_one] at z
  rw [length.2] at zz
  rw [eqPhase] at phase0
  have all : |τ (P.eval (fun d => (1+r*d)⁻¹)) - (τ (cfc (fun z : ℝ => Real.cos ((n:ℝ)*(s^6*z))) H)-r*τ D+r^2*τ (D^2))| ≤
      2*(r*L)^3 + (2+4*B^2)*growth n*s^8 + r*((2+B)*L*growth n*s^4) + r^2*((2+B)*L^2*growth n*s^4) := by
    have z' := mul_le_mul_of_nonneg_left (abs_le.mp z).1 r0
    have z'' := mul_le_mul_of_nonneg_left (abs_le.mp z).2 r0
    have w' := mul_le_mul_of_nonneg_left (abs_le.mp zz).1 (sq_nonneg r)
    have w'' := mul_le_mul_of_nonneg_left (abs_le.mp zz).2 (sq_nonneg r)
    apply abs_le.mpr; constructor <;> linarith only [(abs_le.mp rem).1,(abs_le.mp rem).2,(abs_le.mp phase0).1,(abs_le.mp phase0).2,z',z'',w',w'']
  apply all.trans
  dsimp only [r,modeConstant]
  have expBound (k : ℕ) (hk : 7≤k) : s^k ≤ s^7 := pow_le_pow_of_le_one h0 h1 hk
  have hn' : 0 ≤ growth n := zero_le_one.trans g1
  have bd₁ : 2*L^3*s^9 ≤ 2*L^3*growth n*s^7 := mul_le_mul (by nlinarith only [mul_le_mul_of_nonneg_left g1 (by positivity : 0≤2*L^3)]) (expBound 9 (by decide)) (pow_nonneg h0 _) (by positivity)
  have bd₂ := mul_le_mul_of_nonneg_left (expBound 8 (by decide)) (by positivity : 0≤(2+4*B^2)*growth n)
  have bd₄ := mul_le_mul_of_nonneg_left (expBound 10 (by decide)) (by positivity : 0≤(2+B)*L^2*growth n)
  nlinarith only [bd₁,bd₂,bd₄,mul_nonneg (by positivity : 0≤L^3) (pow_nonneg h0 9),
    mul_nonneg (by positivity : 0≤(2+B)*L*growth n) (pow_nonneg h0 7),mul_nonneg (by positivity : 0≤(2+B)*L^2*growth n) (pow_nonneg h0 10)]

end SynchronousBinary.Six.ClockIntegral
