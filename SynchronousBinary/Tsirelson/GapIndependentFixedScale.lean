import SynchronousBinary.Tsirelson.GapIndependentEigenScale

/-! A simultaneous dilation with explicit fixed coefficients. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA
open IntermediateField

theorem fixed_scale (x : Fin 8 → ℝ) (hx : AlgebraicIndependent ℚ x) (t : ℚ) (ht : t ≠ 0) :
    ∃ L : Subfield ℝ, ∃ σ : L ≃ₐ[ℚ] L,
      (∀ c : ℝ, c ∈ algebraicClosure (normalizedField x) ℝ →
        ∃ y : L, (y : ℝ) = c ∧ σ y = y) ∧
      (∀ c : ℝ, (x 3)⁻¹ * c ∈ algebraicClosure (normalizedField x) ℝ →
        ∃ y : L, (y : ℝ) = c ∧ σ y = (t : L) * y) := by
  let K := normalizedField x
  let A := algebraicClosure K ℝ
  have hz : Transcendental A (x 3) :=
    (Algebra.IsAlgebraic.transcendental_iff K A).mp (normalized_transcendental x hx)
  let L := IntermediateField.adjoin A {x 3}
  let a : L := AdjoinSimple.gen A (x 3)
  obtain ⟨σ,hσ⟩ := transcendental_scale hz t ht
  have ha : σ a = (t:L) * a := hσ
  let τ : L.toSubfield ≃ₐ[ℚ] L.toSubfield :=
    { σ.toRingEquiv with commutes' := by intro q; exact map_ratCast σ q }
  refine ⟨L.toSubfield,τ,?_,?_⟩
  · intro c hc
    exact ⟨algebraMap A L ⟨c,hc⟩,rfl,σ.commutes _⟩
  intro c hc
  let v : A := ⟨_,hc⟩
  refine ⟨a * algebraMap A L v,?_,?_⟩
  · exact mul_inv_cancel_left₀ (hx.ne_zero 3) c
  change σ (a * algebraMap A L v) = (t:L) * (a * algebraMap A L v)
  rw [map_mul,σ.commutes,ha,mul_assoc]

theorem scale_coordinates (x : Fin 8 → ℝ) (hx : AlgebraicIndependent ℚ x) (i : Fin 8) :
    (if i.val < 3 then x i else (x 3)⁻¹ * x i) ∈ normalizedField x := by
  fin_cases i
  · exact normalized_mem x 0
  · exact normalized_mem x 1
  · exact normalized_mem x 2
  · change (x 3)⁻¹ * x 3 ∈ normalizedField x
    rw [inv_mul_cancel₀ (hx.ne_zero 3)]
    exact (normalizedField x).one_mem
  · exact normalized_mem x 3
  · exact normalized_mem x 4
  · exact normalized_mem x 5
  · exact normalized_mem x 6

end SynchronousBinary.Tsirelson.AppendixA
