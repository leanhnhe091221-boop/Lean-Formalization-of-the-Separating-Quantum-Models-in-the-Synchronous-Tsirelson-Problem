import SynchronousBinary.Tsirelson.GapIndependentNormalize
import SynchronousBinary.Tsirelson.GapIndependentScaleOver

/-! The dilation preserves rational identities in the entire ordered
spectrum. It fixes each normalized eigenvalue individually. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA

theorem eigen_scale {n : ℕ} (q : Rigid.Weights n) (x : Fin 8 → ℝ)
    (h : Matches q (pad8 x)) (hx : AlgebraicIndependent ℚ x) (t : ℚ) (ht : t ≠ 0) :
    ∃ L : Subfield ℝ, ∃ s : Rigid.Site n → L, (∀ i, (s i : ℝ) = eigen q x i) ∧
      ∃ σ : L ≃ₐ[ℚ] L, ∀ i, σ (s i) = (t : L) * s i := by
  let K := normalizedField x
  let A := algebraicClosure K ℝ
  have hz : Transcendental A (x 3) :=
    (Algebra.IsAlgebraic.transcendental_iff K A).mp (normalized_transcendental x hx)
  refine scale_over hz (eigen q x) ?_ t ht
  intro i
  have he : (x 3)⁻¹ * eigen q x i ∈ A :=
    mem_algebraicClosure_iff.mpr (normalized_eigen q x h hx i)
  refine ⟨⟨_,he⟩,?_⟩
  change eigen q x i = ((x 3)⁻¹ * eigen q x i) * x 3
  rw [mul_comm _ (x 3),mul_inv_cancel_left₀ (hx.ne_zero 3)]

end SynchronousBinary.Tsirelson.AppendixA
