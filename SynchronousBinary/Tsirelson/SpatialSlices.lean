import SynchronousBinary.Tsirelson.BinarySpatial
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! A vector in the completed Hilbert tensor product determines a compact
antilinear map. We need only one nonzero eigenvalue of the associated positive
operator. In particular there is no separability hypothesis or countable basis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
namespace SynchronousBinary.Tsirelson.Binary
open GrowthAnalysis QuantumCorrelations CommutingStrategy
open scoped TensorProduct ComplexOrder InnerProductSpace
variable {ι : Type}
namespace Slices
open UniformSpace InnerProductSpace ContinuousLinearMap
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def tensors : H →L[ℂ] K →L[ℂ] H ⊗[ℂ] K :=
  (TensorProduct.mk ℂ H K).mkContinuous₂ 1 (by
    intro x y
    change ‖x ⊗ₜ[ℂ] y‖ ≤ _
    rw [TensorProduct.norm_tmul,one_mul])

def slice (ξ : Joint H K) : H →L[ℂ] K →L[ℂ] ℂ :=
  (compL ℂ K (H ⊗[ℂ] K) ℂ ((innerSL ℂ ξ).comp Completion.toComplL)).comp tensors

lemma apply_slice (ξ : Joint H K) (x : H) (y : K) :
    slice ξ x y = inner ℂ ξ ((x ⊗ₜ[ℂ] y : H ⊗[ℂ] K) : Joint H K) := rfl

lemma cont_slice : Continuous (slice (H := H) (K := K)) := by
  unfold slice
  fun_prop

lemma compact_pure (x : H) (y : K) :
    IsCompactOperator (slice ((x ⊗ₜ[ℂ] y : H ⊗[ℂ] K) : Joint H K)) := by
  let g := ContinuousLinearMap.toSpanSingleton ℂ (innerSL ℂ y)
  have he : slice ((x ⊗ₜ[ℂ] y : H ⊗[ℂ] K) : Joint H K) = g.comp (innerSL ℂ x) := by
    apply ContinuousLinearMap.ext
    intro z
    apply ContinuousLinearMap.ext
    intro w
    rw [apply_slice,Completion.inner_coe,TensorProduct.inner_tmul]
    rfl
  rw [he]
  exact (isCompactOperator_of_locallyCompactSpace_rng g).comp_clm (innerSL ℂ x)

lemma compact (ξ : Joint H K) : IsCompactOperator (slice ξ) := by
  induction ξ using Completion.induction_on with
  | hp =>
    have h : IsClosed {T : H →L[ℂ] K →L[ℂ] ℂ | IsCompactOperator T} :=
      isClosed_setOfPred_isCompactOperator
    exact h.preimage cont_slice
  | ih z =>
    induction z using TensorProduct.induction_on with
    | zero =>
      have he : slice ((0 : H ⊗[ℂ] K) : Joint H K) = 0 := by
        ext x y
        simp [apply_slice]
      rw [he]
      exact isCompactOperator_zero
    | add x y hx hy =>
      have he : slice ((x + y : H ⊗[ℂ] K) : Joint H K) =
          slice (x : Joint H K) + slice (y : Joint H K) := by
        ext u v
        simp [apply_slice,Completion.coe_add,inner_add_left]
      rw [he]
      exact hx.add hy
    | tmul x y => exact compact_pure x y

lemma slice_ne {ξ : Joint H K} (hx : ‖ξ‖ = 1) : slice ξ ≠ 0 := by
  intro h
  have van (η : Joint H K) : inner ℂ ξ η = 0 := by
    induction η using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih z =>
      induction z using TensorProduct.induction_on with
      | zero => rw [Completion.coe_zero,inner_zero_right]
      | add x y hx hy => rw [Completion.coe_add,inner_add_right,hx,hy,add_zero]
      | tmul x y => rw [← apply_slice,h]; rfl
  simpa [hx,inner_self_eq_norm_sq_to_K] using van ξ

variable [CompleteSpace H] [CompleteSpace K]

def right (ξ : Joint H K) : H →L⋆[ℂ] K :=
  (toDual ℂ K).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (slice ξ)

def left (ξ : Joint H K) : K →L⋆[ℂ] H :=
  (toDual ℂ H).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (slice ξ).flip

def density (ξ : Joint H K) : H →L[ℂ] H := (left ξ).comp (right ξ)

omit [CompleteSpace H] in
lemma right_inner (ξ : Joint H K) (x : H) (y : K) : inner ℂ (right ξ x) y = slice ξ x y :=
  toDual_symm_apply

omit [CompleteSpace K] in
lemma left_inner (ξ : Joint H K) (x : H) (y : K) : inner ℂ (left ξ y) x = slice ξ x y :=
  toDual_symm_apply

lemma density_inner (ξ : Joint H K) (x y : H) :
    inner ℂ (density ξ x) y = inner ℂ (right ξ y) (right ξ x) :=
  (left_inner ξ y (right ξ x)).trans (right_inner ξ y (right ξ x)).symm

theorem compact_density (ξ : Joint H K) : IsCompactOperator (density ξ) :=
  ((compact ξ).continuous_comp (toDual ℂ K).symm.continuous).continuous_comp (left ξ).continuous

theorem symmetric_density (ξ : Joint H K) : (density ξ).IsSymmetric := by
  intro x y
  change inner ℂ (density ξ x) y = inner ℂ x (density ξ y)
  rw [density_inner,← inner_conj_symm (𝕜 := ℂ) x (density ξ y),density_inner,inner_conj_symm]

theorem density_ne {ξ : Joint H K} (hx : ‖ξ‖ = 1) : density ξ ≠ 0 := by
  intro h
  apply slice_ne hx
  apply ContinuousLinearMap.ext
  intro x
  have e := density_inner ξ x x
  rw [h,zero_apply,inner_zero_left] at e
  have hz := inner_self_eq_zero.mp e.symm
  apply ContinuousLinearMap.ext
  intro y
  rw [← right_inner,hz,inner_zero_left]
  rfl

end Slices
end SynchronousBinary.Tsirelson.Binary
