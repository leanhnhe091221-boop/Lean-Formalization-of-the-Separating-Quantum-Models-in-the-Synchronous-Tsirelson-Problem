import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Tactic

/-! Extension of bounded operators to the completion preserves the algebra
operations and the operator norm. -/
noncomputable section
namespace SynchronousBinary.GrowthAnalysis
open UniformSpace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem completion_operator_ext
    (S T : Completion V →L[ℂ] Completion V) (h : ∀ v : V, S v = T v) : S = T := by
  ext x
  exact Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) h

def completionEnd : (V →L[ℂ] V) →ₐ[ℂ] (Completion V →L[ℂ] Completion V) where
  toFun T := T.completion
  map_zero' := by
    apply completion_operator_ext
    intro v
    simp [ContinuousLinearMap.completion_apply_coe, Completion.coe_zero]
  map_one' := by
    apply completion_operator_ext
    intro v
    simp [ContinuousLinearMap.completion_apply_coe]
  map_add' S T := by
    apply completion_operator_ext
    intro v
    simp [ContinuousLinearMap.completion_apply_coe, Completion.coe_add]
  map_mul' S T := by
    apply completion_operator_ext
    intro v
    change (S*T).completion v = S.completion (T.completion v)
    simp only [ContinuousLinearMap.completion_apply_coe]
    rfl
  commutes' c := by
    apply completion_operator_ext
    intro v
    simp [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.completion_apply_coe,
      Completion.coe_smul]

@[simp] theorem completionEnd_apply_coe (T : V →L[ℂ] V) (v : V) :
    completionEnd T (v : Completion V) = (T v : Completion V) :=
  ContinuousLinearMap.completion_apply_coe T v

theorem completionEnd_norm (T : V →L[ℂ] V) : ‖completionEnd T‖ = ‖T‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    induction x using Completion.induction_on with
    | hp => apply isClosed_le <;> fun_prop
    | ih v => simpa only [completionEnd_apply_coe, Completion.norm_coe] using T.le_opNorm v
  · apply T.opNorm_le_bound (norm_nonneg _)
    intro v
    simpa only [completionEnd_apply_coe, Completion.norm_coe] using
      (completionEnd T).le_opNorm (v : Completion V)

end SynchronousBinary.GrowthAnalysis
