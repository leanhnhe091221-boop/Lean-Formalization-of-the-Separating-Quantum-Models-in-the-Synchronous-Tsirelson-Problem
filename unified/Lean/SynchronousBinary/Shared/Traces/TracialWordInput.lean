import SynchronousBinary.Shared.Traces.TracialWordCompactness
import SynchronousBinary.Shared.Correlations.WordFiltration
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Tactic

/-! Actual projection traces give compact word-state data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.TracialWords
open FourWordSpan
open scoped ComplexOrder InnerProductSpace
variable {ι A : Type*}

def polynomialEval [Ring A] [Algebra ℂ A] (P : ι → A) : WordPolynomial ι →ₗ[ℂ] A :=
  Finsupp.linearCombination ℂ (wordValue P)

theorem wordValue_append [Ring A] (P : ι → A) (u v : List ι) :
    wordValue P (u++v)=wordValue P u*wordValue P v := by simp [wordValue]

theorem wordValue_reverse [Ring A] [StarRing A] (P : ι → A)
    (hP : ∀ i, IsSelfAdjoint (P i)) (w : List ι) :
    wordValue P w.reverse=star (wordValue P w) := by
  induction w with
  | nil => simp [wordValue]
  | cons i w ih =>
    rw [List.reverse_cons,wordValue_append,ih]
    simp [wordValue,star_mul,(hP i).star_eq]

section CStar
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem normalized_positive_map_norm_le (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1) (a : A) :
    ‖τ a‖ ≤ ‖a‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (τ.toPreGNS 1) (τ.toPreGNS a)
  simp only [PositiveLinearMap.preGNS_inner_def,PositiveLinearMap.preGNS_norm_def,
    PositiveLinearMap.ofPreGNS_toPreGNS,star_one,one_mul,hτ,Complex.one_re,
    Real.sqrt_one,one_mul] at h
  have hb := PositiveLinearMap.norm_apply_le_of_nonneg τ (star a*a) (star_mul_self_nonneg a)
  rw [hτ,norm_one,one_mul,CStarRing.norm_star_mul_self] at hb
  have hs := Real.sqrt_le_sqrt ((Complex.re_le_norm _).trans hb)
  simpa only [Real.sqrt_mul_self (norm_nonneg a)] using h.trans hs

omit [PartialOrder A] [StarOrderedRing A] in
theorem projection_word_norm_le (P : ι → A) (hP : ∀ i, IsStarProjection (P i)) (w : List ι) :
    ‖wordValue P w‖ ≤ 1 := by
  induction w with
  | nil =>
    have h1 : IsStarProjection (1 : A) := by
      constructor <;> simp [IsIdempotentElem,IsSelfAdjoint]
    simpa [wordValue] using h1.norm_le
  | cons i w ih =>
    change ‖P i*wordValue P w‖ ≤ 1
    exact (norm_mul_le _ _).trans (by
      simpa using mul_le_mul (hP i).norm_le ih (norm_nonneg _) zero_le_one)

omit [StarOrderedRing A] in
theorem pairing_trace (τ : A →ₚ[ℂ] ℂ) (P : ι → A) (hP : ∀ i, IsSelfAdjoint (P i))
    (p q : WordPolynomial ι) :
    pairing (fun w => τ (wordValue P w)) p q =
      τ (star (polynomialEval P p)*polynomialEval P q) := by
  simp [pairing,polynomialEval,Finsupp.linearCombination_apply,Finsupp.sum,
    wordValue_append,wordValue_reverse P hP,star_sum,star_smul,
    Finset.sum_mul,Finset.mul_sum,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem trace_isWordState (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1)
    (htr : ∀ a b : A, τ (a*b)=τ (b*a))
    (P : ι → A) (hP : ∀ i, IsStarProjection (P i)) :
    IsTracialWordState (fun w => τ (wordValue P w)) := by
  constructor
  · simpa [wordValue] using hτ
  · intro w
    rw [wordValue_reverse P (fun i => (hP i).isSelfAdjoint),map_star]
  · intro u v
    simp only [wordValue_append,htr]
  · intro u v i
    simp only [wordValue_append]
    have hi : P i*P i=P i := (hP i).isIdempotentElem
    simp [wordValue,hi]
  · intro p
    rw [pairing_trace τ P (fun i => (hP i).isSelfAdjoint)]
    exact (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg _))).1
  · intro w
    exact (normalized_positive_map_norm_le τ hτ _).trans (projection_word_norm_le P hP w)

end CStar
end SynchronousBinary.TracialWords
