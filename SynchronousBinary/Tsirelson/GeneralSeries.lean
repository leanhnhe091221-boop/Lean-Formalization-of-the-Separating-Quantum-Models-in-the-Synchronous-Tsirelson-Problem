import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! An operator-valued power series with arbitrary bounded coefficients.
The joint map is analytic in the Banach space of real Taylor coefficients
and the matrix. No eigenvalue multiplicity condition enters this argument. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.GlobalCritical.General
open Filter Topology
open scoped NNReal ENNReal

abbrev Coeff := BoundedContinuousFunction ℕ ℝ

section Algebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (u : ℕ → E →L[ℝ] ℝ) (A : Type*) [NormedRing A] [NormedAlgebra ℝ A]

def term (n : ℕ) : A →L[ℝ] E →L[ℝ] A :=
  ContinuousLinearMap.smulRightL ℝ E A (u n)

lemma term_apply (n : ℕ) (X : A) (a : E) : term u A n X a = u n a • X := rfl

variable (hu : ∀ n a, ‖u n a‖ ≤ ‖a‖)
include hu in
lemma term_bound (n : ℕ) : ‖term u A n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X => ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun a => ?_
  rw [term_apply,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_left (hu n a) (norm_nonneg _)

def expansion : FormalMultilinearSeries ℝ A (E →L[ℝ] A) :=
  fun n => (term u A n).compContinuousMultilinearMap
    (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n A)

include hu in
lemma radius : 1 ≤ (expansion u A).radius := by
  have h := (expansion u A).le_radius_of_bound (r := 1) (max 1 ‖(1:A)‖) (by
    intro n
    simp only [NNReal.coe_one,one_pow,mul_one]
    exact ((term u A n).norm_compContinuousMultilinearMap_le _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (term_bound u A hu n)).trans
        ContinuousMultilinearMap.norm_mkPiAlgebraFin_le))
  simpa using h

def eval (a : E) (X : A) := (expansion u A).sum X a

@[simp] lemma eval_zero (X : A) : eval u A 0 X = 0 := map_zero _

variable [CompleteSpace A]

include hu in
lemma eval_analytic : AnalyticAt ℝ (fun z : E × A => eval u A z.1 z.2) 0 := by
  have h : AnalyticAt ℝ (expansion u A).sum 0 :=
    ⟨expansion u A, _, (expansion u A).hasFPowerSeriesOnBall (zero_lt_one.trans_le (radius u A hu))⟩
  have ht : AnalyticAt ℝ (fun z : E × A => (z.1,(expansion u A).sum z.2)) 0 :=
    ((ContinuousLinearMap.fst ℝ E A).analyticAt 0).prod
      (h.comp (g := (expansion u A).sum) (f := fun z : E × A => z.2) ((ContinuousLinearMap.snd ℝ E A).analyticAt 0))
  exact ((ContinuousLinearMap.apply ℝ A).analyticAt_bilinear _).comp ht

include hu in
lemma eval_hasSum {X : A} (hx : ‖X‖ < 1) (a : E) :
    HasSum (fun k => u k a • X^k) (eval u A a X) := by
  have hm : X ∈ Metric.eball 0 (expansion u A).radius := by
    apply lt_of_lt_of_le _ (radius u A hu)
    simp only [edist_dist,dist_zero_right,ENNReal.ofReal_lt_one,hx]
  have hs := (ContinuousLinearMap.apply ℝ A a).hasSum ((expansion u A).hasSum hm)
  change HasSum (fun k => u k a •
    (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k A (fun _ => X))) (eval u A a X) at hs
  simpa only [
    ContinuousMultilinearMap.mkPiAlgebraFin_apply,List.ofFn_const,List.prod_replicate] using hs

end Algebra
end SynchronousBinary.Tsirelson.GlobalCritical.General
