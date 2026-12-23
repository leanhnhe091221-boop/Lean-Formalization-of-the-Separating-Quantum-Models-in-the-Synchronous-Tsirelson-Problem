import SynchronousBinary.Shared.Analysis.UnitaryPerturbationTaylor
import SynchronousBinary.Shared.Projections.FiniteSpectralTraceNormalForm
import SynchronousBinary.Six.Analysis.SixGapBlocks

/-! Cubic block reduction by conjugating by an actual exponential. The equation
`[K,H]=-O` is a Sylvester equation. Its exact cancellation allows a fourth-order
remainder controlled by `‖K‖³ ‖O‖ + ‖K‖² ‖D‖`; D is the diagonal perturbation. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open UnitaryConjugation
open scoped ComplexOrder CStarAlgebra
variable {A : Type*} [CStarAlgebra A]

def bracket (K X : A) := K*X-X*K

private theorem primitive_orbit (K H O : A) (sk : star K= -K) (key : bracket K H= -O) :
    ‖orbit K H 1-H+O+(1/2:ℝ) • bracket K O+(1/6:ℝ) • bracket K (bracket K O)‖ ≤ 8*‖K‖^3*‖O‖ := by
  let C := bracket K O; let D := bracket K C
  let f (t : ℝ) := orbit K H t-H+t • O+(t^2/2) • C+(t^3/6) • D
  let d (t : ℝ) := -(orbit K O t-O-t • C-(t^2/2) • D)
  have der (t : ℝ) : HasDerivAt f (d t) t := by
    have h2 : HasDerivAt (fun s : ℝ => s^2/2) t t := by convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1 <;> first | rfl | norm_num
    have h3 : HasDerivAt (fun s : ℝ => s^3/6) (t^2/2) t := by convert ((hasDerivAt_id' t).pow 3).div_const 6 using 1 <;> first | rfl | push_cast; ring
    have base : HasDerivAt (orbit K H) (-(orbit K O t)) t := by
      have h := orbit_derivative K H t
      change HasDerivAt _ (orbit K (bracket K H) t) t at h
      simpa only [key,orbit,mul_neg,neg_mul] using h
    convert ((((base.sub_const H).add ((hasDerivAt_id' t).smul_const O)).add (h2.smul_const C)).add (h3.smul_const D)) using 1 <;>
      first | rfl | simp only [d,one_smul]; abel
  have bd (t : ℝ) (ht : |t| ≤ |(1:ℝ)|) : ‖d t‖ ≤ 8*‖K‖^3*‖O‖ := by
    change ‖-(orbit K O t-O-t • C-(t^2/2) • D)‖ ≤ _
    rw [norm_neg]; exact (orbit_second_order K O sk t).trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg t) (by simpa using ht)))
  have cert := UniformTaylor.norm_sub_le f d 1 (8*‖K‖^3*‖O‖) der bd
  simpa only [f,orbit_zero,sub_self,zero_smul,zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),zero_div,
    add_zero,sub_zero,one_smul,one_pow,abs_one,mul_one,C,D] using cert

def quadTerm (K O : A) := (1/2:ℝ) • bracket K O

def oddTerm (K O D : A) := bracket K D + (1/3:ℝ) • bracket K (bracket K O)

/-- Cubic normal form with the odd part retained, before discarding the positive
and negative gapped blocks. -/
theorem cubic_normal_form (K H O D : A) (sk : star K= -K) (key : bracket K H= -O) :
    ‖orbit K (H+D+O) 1-(H+D+quadTerm K O+oddTerm K O D)‖ ≤ 16*‖K‖^3*‖O‖+4*‖K‖^2*‖D‖ := by
  let c := bracket K O; let e := bracket K c
  let RH := orbit K H 1-H+O+(1/2:ℝ) • c+(1/6:ℝ) • e
  let RO := orbit K O 1-O-c-(1/2:ℝ) • e
  let RD := orbit K D 1-D-bracket K D
  have hH := primitive_orbit K H O sk key
  have hO := orbit_second_order K O sk 1
  have hD := orbit_first_order K D sk 1
  simp only [one_smul,one_pow,abs_one,mul_one] at hO hD
  have eq : orbit K (H+D+O) 1-(H+D+quadTerm K O+oddTerm K O D) = RH+RO+RD := by
    simp only [orbit_add,RH,RO,RD,e,c,quadTerm,oddTerm]; module
  rw [eq]; apply (norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
  change ‖RH‖+‖RO‖+‖RD‖ ≤ _
  change ‖RH‖ ≤ _ at hH; change ‖RO‖ ≤ _ at hO; change ‖RD‖ ≤ _ at hD
  linarith only [hH,hO,hD]

/-- Uniform positive-part trace estimate. -/
theorem cubic_normal_trace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (M : VonNeumannAlgebra V) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (unit : τ 1=1) (tr : ∀ x y,τ (x*y)=τ (y*x))
    (K H O D : M.toStarSubalgebra) (sk : star K= -K) (sh : IsSelfAdjoint H) (so : IsSelfAdjoint O)
    (sd : IsSelfAdjoint D) (key : bracket K H= -O) :
    |(τ (H+D+O)⁺).re-(τ (H+D+quadTerm K O+oddTerm K O D)⁺).re| ≤ 16*‖K‖^3*‖O‖+4*‖K‖^2*‖D‖ := by
  have trans (v : M.toStarSubalgebra) (sv : IsSelfAdjoint v) : IsSelfAdjoint (bracket K v) := commutator_selfAdjoint K v sk sv
  have s1 := (sh.add sd).add so
  have s2 := ((sh.add sd).add ((IsSelfAdjoint.all (1/2:ℝ)).smul (trans O so))).add
    ((trans D sd).add ((IsSelfAdjoint.all (1/3:ℝ)).smul (trans _ (trans O so))))
  change IsSelfAdjoint (H+D+quadTerm K O+oddTerm K O D) at s2
  rw [←orbit_positive_part_trace τ tr K _ sk s1 1]
  exact (TracialPositivePart.positive_part_trace_lipschitz M τ tr _ _ (orbit_selfAdjoint K _ sk s1 _) s2).trans
    (by simpa only [unit,Complex.one_re,one_mul] using cubic_normal_form K H O D sk key)

end SynchronousBinary.Six.Front
