import SynchronousBinary.Shared.Analysis.UnitaryConjugationDefinitions
import SynchronousBinary.Shared.Analysis.UniformTaylorBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.CStarAlgebra.Basic

/-! Uniform first- and second-order expansions of actual unitary conjugation.
All constants are explicit and independent of the ambient C-star algebra. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SynchronousBinary.UnitaryConjugation
open NormedSpace
variable {A : Type*} [CStarAlgebra A]

lemma exp_unitary (K : A) (hK : star K= -K) (t : ℝ) : exp (t • K)∈unitary A := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  apply exp_mem_unitary_of_mem_skewAdjoint
  change star (t • K)= -(t • K)
  simp only [star_smul,star_trivial,hK,smul_neg]

lemma orbit_zero (K X : A) : orbit K X 0=X := by simp [orbit]

lemma orbit_norm (K X : A) (hK : star K= -K) (t : ℝ) : ‖orbit K X t‖=‖X‖ := by
  have hn : star (-K)= -(-K) := by rw [star_neg,hK]
  rw [orbit,CStarRing.norm_mul_mem_unitary _ (exp_unitary (-K) hn t),
    CStarRing.norm_mem_unitary_mul _ (exp_unitary K hK t)]

lemma orbit_derivative (K X : A) (t : ℝ) :
    HasDerivAt (orbit K X) (orbit K (K*X-X*K) t) t := by
  have h := ((hasDerivAt_exp_smul_const K t).mul_const X).mul
    (hasDerivAt_exp_smul_const' (-K) t)
  convert h using 1
  all_goals first | rfl | (dsimp [orbit]; noncomm_ring)

lemma commutator_norm_le (K X : A) : ‖K*X-X*K‖≤2*‖K‖*‖X‖ := by
  calc
    _≤‖K*X‖+‖X*K‖ := norm_sub_le _ _
    _≤‖K‖*‖X‖+‖X‖*‖K‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _=_ := by ring

theorem orbit_first_order (K X : A) (hK : star K= -K) (t : ℝ) :
    ‖orbit K X t-X-t • (K*X-X*K)‖≤(4*‖K‖^2*‖X‖)*|t|^2 := by
  have hb (s : ℝ) : ‖orbit K (K*(K*X-X*K)-(K*X-X*K)*K) s‖≤4*‖K‖^2*‖X‖ := by
    rw [orbit_norm K _ hK]
    calc
      _≤2*‖K‖*‖K*X-X*K‖ := commutator_norm_le _ _
      _≤2*‖K‖*(2*‖K‖*‖X‖) := mul_le_mul_of_nonneg_left (commutator_norm_le K X) (by positivity)
      _=_ := by ring
  simpa only [orbit_zero] using UniformTaylor.first_order
    (orbit K X) (orbit K (K*X-X*K)) (orbit K (K*(K*X-X*K)-(K*X-X*K)*K))
    (4*‖K‖^2*‖X‖) (by positivity) (orbit_derivative K X)
    (orbit_derivative K (K*X-X*K)) hb t

theorem orbit_second_order (K X : A) (hK : star K= -K) (t : ℝ) :
    ‖orbit K X t-X-t • (K*X-X*K)-(t^2/2) • (K*(K*X-X*K)-(K*X-X*K)*K)‖≤
      (8*‖K‖^3*‖X‖)*|t|^3 := by
  let C₁ := K*X-X*K
  let C₂ := K*C₁-C₁*K
  have hb (s : ℝ) : ‖orbit K (K*C₂-C₂*K) s‖≤8*‖K‖^3*‖X‖ := by
    rw [orbit_norm K _ hK]
    calc
      _≤2*‖K‖*‖C₂‖ := commutator_norm_le _ _
      _≤2*‖K‖*(2*‖K‖*‖C₁‖) :=
        mul_le_mul_of_nonneg_left (commutator_norm_le K C₁) (by positivity)
      _≤2*‖K‖*(2*‖K‖*(2*‖K‖*‖X‖)) := by
        gcongr
        exact commutator_norm_le K X
      _=_ := by ring
  simpa only [orbit_zero] using UniformTaylor.second_order
    (orbit K X) (orbit K C₁) (orbit K C₂) (orbit K (K*C₂-C₂*K))
    (8*‖K‖^3*‖X‖) (by positivity) (orbit_derivative K X)
    (orbit_derivative K C₁) (orbit_derivative K C₂) hb t

end SynchronousBinary.UnitaryConjugation
