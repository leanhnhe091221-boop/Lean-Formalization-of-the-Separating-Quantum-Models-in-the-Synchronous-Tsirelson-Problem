import SynchronousBinary.Tsirelson.ArithmeticMinpoly
import SynchronousBinary.Tsirelson.WordGenericPoint
import SynchronousBinary.Tsirelson.WordCoordinateBasis

/-! The coordinate pair criterion and recovery of the original
coordinates over the field of all eight reciprocal gaps. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.GapChart

theorem independent_pair (ξ : GapVector) {u v : ℝ} (hu : u ≠ 0) :
    LinearIndependent (parameterField ξ) ![u, v] ∨ v / u ∈ parameterField ξ := by
  rcases dichotomy_ratio ξ (v / u) with h | h
  · left
    apply Fintype.linearIndependent_iff.mpr
    intro b hb
    apply Fintype.linearIndependent_iff.mp h b
    simp [Fin.sum_univ_two,Algebra.smul_def] at hb ⊢
    apply mul_right_cancel₀ hu
    rw [add_mul,mul_assoc _ (v / u),div_mul_cancel₀ _ hu,zero_mul]
    exact hb
  · exact .inr h

theorem coordinates_adjoin {κ : Type*} {T : GapChart κ} {z : GapVector} (hz : z ∈ T.U)
    {θ : ℝ} (hw : ∀ i, T.normalized z i ∈
      IntermediateField.adjoin (parameterField (invGaps z)) ({θ} : Set ℝ)) :
    (∀ i, T.unused z i ∈ IntermediateField.adjoin (parameterField (invGaps z)) ({θ} : Set ℝ)) ∧
    (∀ i, (limitingCoefficients z (T.M z) i - 2*T.M z i 7 - 2*T.R z i 7) / z 7 ∈
      IntermediateField.adjoin (parameterField (invGaps z)) ({θ} : Set ℝ)) := by
  let K := IntermediateField.adjoin (parameterField (invGaps z)) ({θ} : Set ℝ)
  have hc (i : Fin 8) : z i ∈ K := by
    have h : (z i)⁻¹ ∈ K := K.algebraMap_mem (parameterEmbedding (invGaps z) i)
    simpa only [inv_inv] using K.inv_mem h
  have h (a : ℝ) (ha : a / z 7 ∈ K) : a ∈ K := by
    simpa only [div_mul_cancel₀ _ (T.positive z hz 7).ne'] using K.mul_mem ha (hc 7)
  have hm (i j : Fin 8) : T.M z i j ∈ K := h _ (hw (.inr (.inl (i,j))))
  have hr (i j : Fin 8) : T.R z i j ∈ K := h _ (hw (.inr (.inr (i,j))))
  have h2 : (2 : ℝ) ∈ K := by simp
  refine ⟨fun i => h _ (hw (.inl i)),fun i => ?_⟩
  have hl : limitingCoefficients z (T.M z) i ∈ K :=
    K.add_mem (K.div_mem (hm i i) (hc i)) (K.div_mem (hm 7 7) (hc 7))
  exact K.div_mem (K.sub_mem (K.sub_mem hl (K.mul_mem h2 (hm i 7)))
    (K.mul_mem h2 (hr i 7))) (hc 7)

end SynchronousBinary.Tsirelson.Word.GapChart
