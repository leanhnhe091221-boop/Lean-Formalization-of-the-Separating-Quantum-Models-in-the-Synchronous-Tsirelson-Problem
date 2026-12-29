import SynchronousBinary.Tsirelson.GapIndependentPower

/-! Inclusion of the relative parameter field into the field of reciprocal
gaps and extension of polynomial expressions along this inclusion. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word

open Polynomial IntermediateField

lemma relative_field_le {z : GapVector} (hz : AlgebraicIndependent ℚ z) :
    ∀ x : ℝ, x ∈ relativeField z → x ∈ parameterField (invGaps z) := by
  intro x hx
  unfold parameterField invGaps
  rw [← relativeField_adjoin_dilation (hz.ne_zero 7)]
  let A := IntermediateField.adjoin (relativeField z) ({z 7} : Set ℝ)
  exact A.algebraMap_mem (⟨x,hx⟩ : relativeField z)

theorem primitive_tower {z : GapVector} (hz : AlgebraicIndependent ℚ z)
    {θ x : ℝ} (hx : ∃ p : Polynomial (relativeField z), Polynomial.aeval θ p = x) :
    x ∈ IntermediateField.adjoin (parameterField (invGaps z)) ({θ} : Set ℝ) := by
  let K := parameterField (invGaps z)
  let F := IntermediateField.adjoin K ({θ} : Set ℝ)
  obtain ⟨p,rfl⟩ := hx
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [_root_.map_add]
    exact F.add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact F.mul_mem (F.algebraMap_mem (⟨a,relative_field_le hz a a.property⟩ : K))
      (F.pow_mem (IntermediateField.mem_adjoin_simple_self K θ) n)

end SynchronousBinary.Tsirelson.Word
