import Mathlib.FieldTheory.PrimitiveElement
import SynchronousBinary.Tsirelson.GapIndependentRelative

/-! A finite algebraic real tuple and a primitive element generate one another by
polynomial evaluation over the original coefficient field. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word

open IntermediateField Polynomial
set_option maxHeartbeats 480000

theorem finite_primitive {J : Type*} [Finite J] (K : IntermediateField ℚ ℝ)
    (w : J → ℝ) (hw : ∀ j, IsAlgebraic K (w j)) :
    ∃ θ : ℝ, IsAlgebraic K θ ∧ θ ∈ Algebra.adjoin K (Set.range w) ∧
      ∀ j, ∃ p : Polynomial K, Polynomial.aeval θ p = w j := by
  let E := IntermediateField.adjoin K (Set.range w)
  have alg : ∀ x ∈ Set.range w, IsAlgebraic K x := by
    rintro _ ⟨j,rfl⟩
    exact hw j
  have : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin (fun x h => (alg x h).isIntegral)
  obtain ⟨α,hα⟩ := Field.exists_primitive_element K E
  have h : IsIntegral K α := IsIntegral.of_finite K α
  refine ⟨E.val α, (h.map E.val).isAlgebraic, ?_, ?_⟩
  · rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic alg]
    exact α.property
  intro j
  have ha := (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic h.isAlgebraic).mp hα
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  let x : E := ⟨w j, IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)⟩
  have hx : x ∈ (Polynomial.aeval α : Polynomial K →ₐ[K] E).range := by
    rw [ha]
    exact Set.mem_univ x
  obtain ⟨p,hp⟩ := hx
  exact ⟨p, (Polynomial.aeval_algHom_apply E.val α p).trans (congrArg E.val hp)⟩

end SynchronousBinary.Tsirelson.Word
