import SynchronousBinary.Shared.Traces.TracialWordPrefix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! Orthogonal projections on the completed GNS space of a word state. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.TracialWords
variable {ι : Type*}

theorem pairing_sub_left (f : List ι → ℂ) (p q r : WordPolynomial ι) :
    pairing f (p-q) r = pairing f p r - pairing f q r := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ q, pairing_add_left, pairing_smul_left]
  simp [sub_eq_add_neg]

theorem prefixPre_idempotent_norm (f : List ι → ℂ) (hf : IsTracialWordState f)
    (i : ι) (p : PreHilbert f hf) :
    ‖prefixPre f hf i (prefixPre f hf i p) - prefixPre f hf i p‖ = 0 := by
  let d : PreHilbert f hf := prefixPre f hf i (prefixPre f hf i p) - prefixPre f hf i p
  have h : pairing f d d = 0 := by
    change pairing f (prefixLinear i (prefixLinear i p) - prefixLinear i p) d = 0
    rw [pairing_sub_left, pairing_prefix_twice f hf, sub_self]
  have hn := norm_sq_eq_re_inner (𝕜 := ℂ) d
  change ‖d‖ ^ 2 = (pairing f d d).re at hn
  rw [h, Complex.zero_re] at hn
  change ‖d‖ = 0
  nlinarith [norm_nonneg d]

def projectionOperator (f : List ι → ℂ) (hf : IsTracialWordState f) (i : ι) :
    Hilbert f hf →L[ℂ] Hilbert f hf := (prefixContinuous f hf i).completion

@[simp] theorem projectionOperator_coe (f : List ι → ℂ) (hf : IsTracialWordState f)
    (i : ι) (p : PreHilbert f hf) :
    projectionOperator f hf i (p : Hilbert f hf) =
      (prefixPre f hf i p : Hilbert f hf) := by
  exact ContinuousLinearMap.completion_apply_coe _ _

theorem projectionOperator_selfAdjoint (f : List ι → ℂ) (hf : IsTracialWordState f)
    (i : ι) : IsSelfAdjoint (projectionOperator f hf i) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => apply isClosed_eq <;> fun_prop
  | ih p q =>
    simp only [ContinuousLinearMap.coe_coe, projectionOperator_coe,
      UniformSpace.Completion.inner_coe]
    exact pairing_prefix f i p q

theorem projectionOperator_idempotent (f : List ι → ℂ) (hf : IsTracialWordState f)
    (i : ι) : IsIdempotentElem (projectionOperator f hf i) := by
  change projectionOperator f hf i * projectionOperator f hf i = projectionOperator f hf i
  ext x
  change projectionOperator f hf i (projectionOperator f hf i x) = projectionOperator f hf i x
  induction x using UniformSpace.Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih p =>
    simp only [projectionOperator_coe]
    apply sub_eq_zero.mp
    rw [← UniformSpace.Completion.coe_sub]
    apply norm_eq_zero.mp
    rw [UniformSpace.Completion.norm_coe]
    exact prefixPre_idempotent_norm f hf i p

theorem projectionOperator_isStarProjection (f : List ι → ℂ)
    (hf : IsTracialWordState f) (i : ι) : IsStarProjection (projectionOperator f hf i) :=
  ⟨projectionOperator_idempotent f hf i, projectionOperator_selfAdjoint f hf i⟩

end SynchronousBinary.TracialWords
