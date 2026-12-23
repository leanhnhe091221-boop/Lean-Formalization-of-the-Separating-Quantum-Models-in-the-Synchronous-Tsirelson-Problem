import SynchronousBinary.Six.Analysis.SixAbsoluteGap
import SynchronousBinary.Shared.Traces.TracialSequenceTrace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.PSeries

/-! Absolutely convergent trace-power series for the integral in `clock.tex`.
The geometric majorant depends only on a positive lower bound for the two
length lists. The two PVMs need not commute. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.ClockIntegral
open MatrixAnalysis MeasureTheory Filter Set
open scoped ComplexOrder CStarAlgebra MatrixOrder Matrix.Norms.L2Operator Topology
variable {I J A : Type*} [Fintype I] [Fintype J] [CStarAlgebra A]

/-- Functional calculus on one PVM, separately at each end of the path. -/
def diagonalField (F : Resolution I A) : (I → ℂ) →⋆ₐ[ℂ] A where
  toFun v := ∑ i,v i • F.proj i
  map_zero' := by simp
  map_one' := by simpa using F.total
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_mul' a b := by
    classical
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum,Finset.sum_eq_single i]
    · simp only [Pi.mul_apply,smul_mul_assoc,mul_smul_comm,smul_smul,F.idem,mul_comm (a i) (b i)]
    · intro j _ ne; simp only [smul_mul_assoc,mul_smul_comm,F.orth _ _ (Ne.symm ne),smul_zero]
    · simp
  map_star' v := by simp only [Pi.star_apply,star_sum,star_smul,(F.selfAdjoint _).star_eq]
  commutes' z := by simp only [Pi.algebraMap_apply,Algebra.algebraMap_self_apply,← Finset.smul_sum,F.total,Algebra.algebraMap_eq_smul_one]

def endField (F : Resolution I A) (a phase : I → ℝ) (t : ℝ) :=
  diagonalField F (fun i => Complex.exp (((-a i*t : ℝ):ℂ)+(phase i:ℂ)*Complex.I))

def roundTrip (F : Resolution I A) (E : Resolution J A) (a φ : I → ℝ) (b ψ : J → ℝ) (t : ℝ) :=
  endField F a φ t * endField E b ψ t

lemma endField_continuous (F : Resolution I A) (a φ : I → ℝ) : Continuous (endField F a φ) :=
  (map_continuous (diagonalField F)).comp (by fun_prop)

lemma endField_norm_le [Nonempty I] (F : Resolution I A) (a φ : I → ℝ) {m : ℝ} (hm : ∀ i,m ≤ a i) {t : ℝ} (ht : 0 ≤ t) :
    ‖endField F a φ t‖ ≤ Real.exp (-m*t) := by
  apply (NNReal.coe_le_coe.mpr (NonUnitalStarAlgHom.nnnorm_apply_le (diagonalField F) _)).trans
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro i
  rw [Complex.norm_exp]; simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hm i)) ht)

/-- The n-th (n indexed from zero) trace-power term of the logarithmic integral. -/
def term (τ : A →ₗ[ℝ] ℝ) (Z : ℝ → A) (n : ℕ) (t : ℝ) := τ ((Z t)^(n+1))/((n:ℝ)+1)

def clockD (τ : A →ₗ[ℝ] ℝ) (F : Resolution I A) (E : Resolution J A) (a φ : I → ℝ) (b ψ : J → ℝ) : ℝ :=
  -(∫ t in Ioi 0, ∑' n : ℕ, term τ (roundTrip F E a φ b ψ) n t)

lemma roundTrip_bound [Nonempty I] [Nonempty J] (F : Resolution I A) (E : Resolution J A)
    (a φ : I → ℝ) (b ψ : J → ℝ) {m k : ℝ} (ha : ∀ i,m ≤ a i) (hb : ∀ j,k ≤ b j) {t : ℝ} (ht : 0 ≤ t) :
    ‖roundTrip F E a φ b ψ t‖ ≤ Real.exp (-(m+k)*t) := by
  apply (norm_mul_le ..).trans
  apply (mul_le_mul (endField_norm_le F a φ ha ht) (endField_norm_le E b ψ hb ht) (norm_nonneg _) (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add]; congr 1; ring

private def major (η : ℝ) (n : ℕ) (t : ℝ) := Real.exp ((-η*((n:ℝ)+1))*t)/((n:ℝ)+1)

private lemma major_integrable {η : ℝ} (hη : 0<η) (n : ℕ) : IntegrableOn (major η n) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (a := -η*((n:ℝ)+1)) (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hη) (by positivity)) 0).div_const _

private lemma major_integral {η : ℝ} (hη : 0<η) (n : ℕ) :
    ∫ t in Ioi 0, major η n t = η⁻¹ * (1/((n:ℝ)+1)^2) := by
  simp only [major,integral_div,integral_exp_mul_Ioi (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hη) (by positivity : 0<(n:ℝ)+1)),mul_zero,Real.exp_zero]
  field_simp

lemma term_bound [Nontrivial A] (τ : A →ₗ[ℝ] ℝ) (hτ : ∀ a, |τ a| ≤ ‖a‖) (Z : ℝ → A)
    {η : ℝ} (hZ : ∀ t, 0 ≤ t → ‖Z t‖ ≤ Real.exp (-η*t)) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |term τ Z n t| ≤ major η n t := by
  rw [term,abs_div, abs_of_pos (by positivity : 0<(n:ℝ)+1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc _ ≤ ‖Z t‖^(n+1) := (hτ _).trans (norm_pow_le ..)
       _ ≤ (Real.exp (-η*t))^(n+1) := pow_le_pow_left₀ (norm_nonneg _) (hZ t ht) _
       _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- Interchange on the positive half-line. This does not use normal convergence
on a neighborhood of t=0, where the logarithm is singular. -/
theorem integrated_power_series [Nontrivial A] (τ : A →ₗ[ℝ] ℝ) (ct : Continuous τ) (hτ : ∀ a, |τ a| ≤ ‖a‖)
    (Z : ℝ → A) (cz : Continuous Z) {η : ℝ} (hη : 0 < η) (hZ : ∀ t, 0 ≤ t → ‖Z t‖ ≤ Real.exp (-η*t)) :
    HasSum (fun n : ℕ => ∫ t in Ioi 0, term τ Z n t) (∫ t in Ioi 0, ∑' n : ℕ, term τ Z n t) := by
  have bd (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖term τ Z n t‖ ≤ major η n t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact term_bound τ hτ Z hZ n ht.le
  have hi (n : ℕ) : IntegrableOn (term τ Z n) (Ioi 0) := by
    refine (major_integrable hη n).mono' ?_ (bd n)
    exact ((ct.comp (cz.pow (n+1))).div_const _).aestronglyMeasurable
  apply hasSum_integral_of_summable_integral_norm hi
  have sm : Summable (fun n : ℕ => η⁻¹*(1/((n:ℝ)+1)^2)) := by
    apply Summable.mul_left
    simpa only [Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).mpr ((Real.summable_one_div_nat_pow (p:=2)).mpr (by decide)))
  apply sm.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
  intro n
  rw [← major_integral hη]
  exact integral_mono_ae (hi n).norm (major_integrable hη n) (bd n)

/-- Each finite-PVM path has the absolutely summed integral representation. -/
theorem clockD_eq_series [Nontrivial A] [Nonempty I] [Nonempty J] (τ : A →ₗ[ℝ] ℝ) (ct : Continuous τ)
    (hτ : ∀ a, |τ a| ≤ ‖a‖) (F : Resolution I A) (E : Resolution J A) (a φ : I → ℝ) (b ψ : J → ℝ)
    {m k : ℝ} (ha : ∀ i,m ≤ a i) (hb : ∀ j,k ≤ b j) (hmk : 0<m+k) :
    clockD τ F E a φ b ψ = -(∑' n : ℕ, ∫ t in Ioi 0, term τ (roundTrip F E a φ b ψ) n t) := by
  apply congrArg Neg.neg
  exact (integrated_power_series τ ct hτ _ ((endField_continuous F _ _).mul (endField_continuous E _ _)) hmk
    (fun _ ht => roundTrip_bound F E a φ b ψ ha hb ht)).tsum_eq.symm

lemma normalized_trace_contracts (M : FiniteModel) (x : M.algebra.toStarSubalgebra) : |(M.trace x).re| ≤ ‖x‖ :=
  (Complex.abs_re_le_norm _).trans ((TracialUltrapower.norm_trace_le_traceTwoNorm M.trace M.normalized x).trans
    (TracialUltrapower.traceTwoNorm_le M.trace M.normalized x))

end SynchronousBinary.Six.ClockIntegral
