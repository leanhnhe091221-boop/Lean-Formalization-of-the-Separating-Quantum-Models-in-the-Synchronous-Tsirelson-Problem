import SynchronousBinary.Tsirelson.GapIndependentScale

noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA
open IntermediateField
set_option maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem scale_over {K : Type} [Field K] [CharZero K] [Algebra K ℝ]
    {ι : Type*} {z : ℝ} (hz : Transcendental K z)
    (e : ι → ℝ) (h : ∀ i, ∃ c : K, e i = algebraMap K ℝ c * z)
    (t : ℚ) (ht : t ≠ 0) :
    ∃ L : Subfield ℝ, ∃ s : ι → L, (∀ i, (s i : ℝ) = e i) ∧
      ∃ σ : L ≃ₐ[ℚ] L, ∀ i, σ (s i) = (t : L) * s i := by
  choose c hc using h
  let L := IntermediateField.adjoin K {z}
  let a : L := AdjoinSimple.gen K z
  obtain ⟨σ,hσ⟩ := transcendental_scale hz t ht
  have ha : σ a = (t:L) * a := hσ
  let τ : L.toSubfield ≃ₐ[ℚ] L.toSubfield :=
    { σ.toRingEquiv with commutes' := by intro q; exact map_ratCast σ q }
  refine ⟨L.toSubfield,fun i => algebraMap K L (c i) * a,?_,τ,?_⟩
  · intro i
    exact (hc i).symm
  intro i
  change σ (algebraMap K L (c i) * a) = (t : L) * (algebraMap K L (c i) * a)
  rw [map_mul,σ.commutes,ha,mul_left_comm]

end SynchronousBinary.Tsirelson.AppendixA
