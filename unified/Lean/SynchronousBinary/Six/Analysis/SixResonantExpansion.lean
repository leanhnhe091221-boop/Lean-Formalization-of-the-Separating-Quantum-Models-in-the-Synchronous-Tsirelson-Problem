import SynchronousBinary.Six.Analysis.SixModeError

/-! Summation of the resonance expansion.  The remainder for ε=s³ is bounded
by C s⁷, where C is computed solely from the supplied arrays. In particular
*the same* estimate applies in every nonzero matrix dimension. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Six.ClockIntegral
open Real MeasureTheory Filter Set
open scoped ComplexOrder CStarAlgebra Topology
variable {A : Type*} [CStarAlgebra A] {I J : Type} [Fintype I] [Fintype J]

def modeWeight (n : ℕ) : ℝ := 1/(2*((n:ℝ)+1)^2)
lemma weight_pos (n : ℕ) : 0 < modeWeight n := by unfold modeWeight; positivity
lemma weight_sum : HasSum modeWeight (π^2/12) := by
  have h := ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two).mul_left (1/2:ℝ)
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_pow (by decide : 2≠0),div_zero,sub_zero,Nat.cast_add_one] at h
  rw [show π^2/12 = 1/2*(π^2/6) by ring]
  exact h.congr_fun fun n => by unfold modeWeight; field_simp

lemma summable_growth_weight : Summable (fun n => modeWeight n*growth (n+1)) := by
  have h := (Real.summable_nat_rpow.mpr (by norm_num : (2:ℝ)/3-2 < -1)).mul_left (1/2:ℝ)
  apply ((summable_nat_add_iff 1).mpr h).congr
  intro n
  simp only [Nat.cast_add_one,modeWeight,growth,Real.rpow_sub (by positivity : 0<(n:ℝ)+1),Real.rpow_ofNat]
  field_simp

def seriesMass := ∑' n : ℕ, modeWeight n*growth (n+1)
lemma seriesMass_nonneg : 0 ≤ seriesMass := tsum_nonneg (fun n => mul_nonneg (weight_pos n).le (zero_le_one.trans (growth_one (Nat.succ_pos _))))

def errorConstant (L B : ℝ) := seriesMass*modeConstant L B + B^2/8
lemma errorConstant_nonneg {L B : ℝ} (l : 0 ≤ L) (b : 0 ≤ B) : 0 ≤ errorConstant L B := by
  unfold errorConstant modeConstant; have := seriesMass_nonneg; positivity

/-- Robustness of absolutely convergent scalar series, including summability of
the unknown series as part of the argument. -/
private theorem series_error {a b w : ℕ → ℝ} {S : ℝ} (hb : HasSum b S) (hw : Summable w)
    (h : ∀ n,|a n-b n| ≤ w n) : |(∑' n,a n)-S| ≤ ∑' n,w n := by
  let f : ℕ → ℝ := fun n => a n-b n
  have nh : ∀ n, ‖f n‖ ≤ w n := fun n => h n
  have sf : Summable f := hw.of_norm_bounded nh
  have sa : Summable a := by
    apply (sf.add hb.summable).congr; intro n; change a n-b n+b n = a n; ring
  have e : (∑' n, a n) - S = ∑' n, f n := (hb.tsum_eq ▸ (sa.tsum_sub hb.summable).symm)
  rw [e]
  exact tsum_of_norm_bounded hw.hasSum nh

private lemma cos_weight_sum [PartialOrder A] [StarOrderedRing A] (τ : A →ₗ[ℝ] ℝ) (unit : τ 1=1)
    (ct : Continuous τ) (S : A) (sa : IsSelfAdjoint S) (h : ℝ) (h0 : 0≤h) (small : ∀ z ∈ spectrum ℝ S, |h*z| ≤ 2*π) :
    HasSum (fun n : ℕ => modeWeight n * τ (cfc (fun z : ℝ => Real.cos (((n:ℝ)+1)*(h*z))) S))
      (π^2/12-(π*h/4*τ (CFC.abs S) - h^2/8*τ (S^2))) := by
  have H := weight_sum.sub (phase_variation_linear τ ct S sa h h0 small)
  apply H.congr_fun; intro n
  let d := ((n:ℝ)+1)^2
  let f (z : ℝ) := Real.cos (((n:ℝ)+1)*(h*z))
  have field : cfc (fun z : ℝ => (1-f z)/d) S = d⁻¹ • (1 - cfc f S) := by
    rw [show (fun z : ℝ => (1-f z)/d) = fun z => d⁻¹*(1-f z) by funext; ring,
      cfc_const_mul d⁻¹ (fun z => 1-f z) S (by unfold f; fun_prop),cfc_sub (fun _ : ℝ => 1) f S (by fun_prop) (by unfold f; fun_prop),cfc_const_one ℝ S sa]
  symm
  change modeWeight n-1/2*τ (cfc (fun z : ℝ => (1-f z)/d) S) = modeWeight n*τ (cfc f S)
  rw [field,map_smul,map_sub,smul_eq_mul,unit]
  dsimp [modeWeight,d]; field_simp; ring

/-- Uniform resonant limit (`resonance.tex`). Lengths and phases are as in the
manuscript: for ε=s³ we have h=s⁶. There are no commutation assumptions between
left and right PVMs. The explicit positive-parameter remainder is o(ε²). -/
theorem resonance_expansion [Nontrivial A] [PartialOrder A] [StarOrderedRing A] [Nonempty I] [Nonempty J]
    (τ : A →ₗ[ℝ] ℝ) (unit : τ 1=1) (tr : ∀ a b,τ (a*b)=τ (b*a)) (starτ : ∀ a,τ (star a)=τ a)
    (ct : Continuous τ) (normτ : ∀ a, |τ a| ≤ ‖a‖) (F : Resolution I A) (E : Resolution J A)
    (a x : I → ℝ) (b y : J → ℝ) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (lSmall : s^3*lengthBound a b ≤ 1) (pSmall : s^6*lengthBound x y ≤ 1) :
    let H := pvmField F x+pvmField E y
    let D := pvmField F a-pvmField E b
    |clockD τ F E (fun i => 1+s^3*a i) (fun i => s^6*x i) (fun j => 1-s^3*b j) (fun j => s^6*y j) -
      (-π^2/12+π^2*s^3/24*τ D + s^6*(-π^2/48*τ (D^2)+π/4*τ (CFC.abs H)))| ≤
        errorConstant (lengthBound a b) (lengthBound x y)*s^7 := by
  let L := lengthBound a b; let B := lengthBound x y
  let H := pvmField F x+pvmField E y; let D := pvmField F a-pvmField E b
  let T := τ (D^2); let V := τ (CFC.abs H)
  let r := s^3/2; let h := s^6
  let Z := roundTrip F E (fun i => 1+s^3*a i) (fun i => h*x i) (fun j => 1-s^3*b j) (fun j => h*y j)
  let actual (n : ℕ) := ∫ t in Ioi 0, term τ Z n t
  let cosTerm (n : ℕ) := τ (cfc (fun z : ℝ => Real.cos (((n:ℝ)+1)*(h*z))) H)
  let ideal (n : ℕ) := modeWeight n*(cosTerm n-r*τ D+r^2*T)
  let K := modeConstant L B
  have N : ‖H‖ ≤ B := (norm_add_le ..).trans (add_le_add (pvmField_norm F x) (pvmField_norm E y))
  have h0 : 0 ≤ h := pow_nonneg s0 _
  have Hcos := cos_weight_sum τ unit ct H ((pvmField_selfAdjoint _ _).add (pvmField_selfAdjoint _ _)) h h0 (fun z hz => by
    rw [abs_mul,abs_of_nonneg h0]; exact (mul_le_mul_of_nonneg_left ((spectrum.norm_le_norm_of_mem hz).trans N) h0).trans (pSmall.trans (by linarith only [Real.two_le_pi])))
  let sum := π^2/12 - (π*h/4*V-h^2/8*τ (H^2)) - (π^2/12)*(r*τ D) + (π^2/12)*(r^2*T)
  have sumid : HasSum ideal sum := by
    apply ((Hcos.sub (weight_sum.mul_right (r*τ D))).add (weight_sum.mul_right (r^2*T))).congr_fun
    intro n; dsimp only [ideal,cosTerm]; ring
  have mode (n) : |actual n-ideal n| ≤ modeWeight n*growth (n+1)*(K*s^7) := by
    have he := integrated_mode τ F E a x b y (s^3) h (by simpa only [abs_of_nonneg (pow_nonneg s0 3)] using lSmall) n
    have me := mode_error τ tr starτ normτ F E a x b y s0 s1 lSmall pSmall (n+1) (Nat.succ_pos n)
    change |(∫ t in Ioi 0,term τ Z n t) - modeWeight n*(cosTerm n-r*τ D+r^2*T)| ≤ _
    rw [he]; change |modeWeight n*_ - modeWeight n*(cosTerm n-r*τ D+r^2*T)| ≤ _
    rw [← mul_sub,abs_mul,abs_of_pos (weight_pos n)]
    simp only [Nat.cast_add_one] at me
    exact (mul_le_mul_of_nonneg_left me (weight_pos n).le).trans_eq (by ring)
  have err := series_error sumid (summable_growth_weight.mul_right (K*s^7)) mode
  rw [tsum_mul_right] at err
  change |(∑' n,actual n)-sum| ≤ seriesMass*(K*s^7) at err
  have clk := clockD_eq_series τ ct normτ F E (fun i => 1+s^3*a i) (fun i => h*x i) (fun j => 1-s^3*b j) (fun j => h*y j)
    (m := 1-s^3*arrayBound a) (k := 1-s^3*arrayBound b) (fun i => by
      have v := (abs_le.mp (le_arrayBound a i)).1; nlinarith only [mul_le_mul_of_nonneg_left v (pow_nonneg s0 3)])
    (fun i => by nlinarith only [mul_le_mul_of_nonneg_left ((abs_le.mp (le_arrayBound b i)).2) (pow_nonneg s0 3)])
    (by dsimp [lengthBound] at lSmall; linarith only [lSmall])
  have H2 : |τ (H^2)| ≤ B^2 := (normτ _).trans ((norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) N 2))
  have corr : |h^2/8*τ (H^2)| ≤ (B^2/8)*s^7 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤h^2/8)]
    calc _ ≤ (h^2/8)*B^2 := mul_le_mul_of_nonneg_left H2 (by positivity)
         _ = (B^2/8)*s^12 := by dsimp [h]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one s0 s1 (by decide)) (by positivity)
  change |_ - (-π^2/12+π^2*s^3/24*τ D+s^6*(-π^2/48*T+π/4*V))| ≤ errorConstant L B*s^7
  rw [clk]
  change |-(∑' n,actual n) - _| ≤ _
  have alg : -(∑' n,actual n)-(-π^2/12+π^2*s^3/24*τ D+s^6*(-π^2/48*T+π/4*V)) =
      -((∑' n,actual n)-sum) - h^2/8*τ (H^2) := by dsimp only [sum,h,r]; ring
  rw [alg,sub_eq_add_neg]; apply (abs_add_le ..).trans
  rw [abs_neg,abs_neg]; exact (add_le_add err corr).trans_eq (by unfold errorConstant; dsimp only [K]; ring)

end SynchronousBinary.Six.ClockIntegral
