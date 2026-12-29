import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Real.Basic

/-! Appendix A.2. Dilation in a single transcendental coordinate, fixing
a field containing the normalized roots. No relabeling is needed. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA
open IntermediateField
set_option maxHeartbeats 160000

theorem transcendental_scale {K : Type} [Field K] [CharZero K] [Algebra K ℝ]
    {z : ℝ} (hz : Transcendental K z) (t : ℚ) (ht : t ≠ 0) :
    ∃ σ : (IntermediateField.adjoin K {z}) ≃ₐ[K] (IntermediateField.adjoin K {z}),
      σ (AdjoinSimple.gen K z) = t * AdjoinSimple.gen K z := by
  let w := (t : ℝ) * z
  let A := IntermediateField.adjoin K {z}
  let B := IntermediateField.adjoin K {w}
  have ht' : (t : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr ht
  have hw : Transcendental K w := by
    intro ha
    have ha' : IsAlgebraic K ((t:ℝ)⁻¹) := by
      simpa using (isAlgebraic_algebraMap (A := ℝ) (t⁻¹ : K))
    apply hz
    have he := ha'.mul ha
    change IsAlgebraic K ((t : ℝ)⁻¹ * ((t : ℝ) * z)) at he
    rwa [inv_mul_cancel_left₀ ht'] at he
  have hBA : B = A := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      apply Set.singleton_subset_iff.mpr
      exact A.mul_mem (SubfieldClass.ratCast_mem A t) (AdjoinSimple.gen K z).property
    · apply IntermediateField.adjoin_le_iff.mpr
      apply Set.singleton_subset_iff.mpr
      have he := B.mul_mem (B.inv_mem (SubfieldClass.ratCast_mem B t)) (AdjoinSimple.gen K w).property
      change (t:ℝ)⁻¹ * ((t:ℝ) * z) ∈ B at he
      rwa [inv_mul_cancel_left₀ ht'] at he
  let f := RatFunc.algEquivOfTranscendental z hz
  let g := RatFunc.algEquivOfTranscendental w hw
  refine ⟨(f.symm.trans g).trans (IntermediateField.equivOfEq hBA),?_⟩
  rw [AlgEquiv.trans_apply,AlgEquiv.trans_apply]
  unfold f g
  rw [RatFunc.algEquivOfTranscendental_symm_gen]
  apply Subtype.ext
  change (RatFunc.algEquivOfTranscendental w hw RatFunc.X : ℝ) = w
  exact RatFunc.algEquivOfTranscendental_X w hw

end SynchronousBinary.Tsirelson.AppendixA
