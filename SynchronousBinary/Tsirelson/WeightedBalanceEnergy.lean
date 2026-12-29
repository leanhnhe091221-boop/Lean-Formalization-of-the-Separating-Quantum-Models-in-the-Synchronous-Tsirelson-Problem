import SynchronousBinary.Tsirelson.WeightedBalanceFlag
import SynchronousBinary.Tsirelson.WeightedBalanceFrame
import SynchronousBinary.Tsirelson.WeightedBalanceRadius

/-! Lower bound for the log-volume functional. For each singular
frame choose one set of minors, whose nonvanishing persists in a
neighborhood. Compactness makes the resulting bound uniform. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Balance
open Module LinearMap
set_option maxHeartbeats 450000

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

open Filter Topology
variable {I : Type} [Fintype I]

private theorem energy_of_axes (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (V : I → Submodule ℂ H) (δ : ℝ) (hδ : 0 < δ)
    (hs : ∀ W : Submodule ℂ H, ∑ i, w i * (finrank ℂ (V i ⊓ W : Submodule ℂ H) : ℝ) ≤
      (finrank ℂ W : ℝ) + δ)
    (ht : (finrank ℂ H : ℝ) - δ ≤ ∑ i, w i * (finrank ℂ (V i) : ℝ))
    (e : idx H → H) (he : Orthonormal ℂ e) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 e, ∀ g : H ≃ₗ[ℂ] H, ⇑(axis g.toLinearMap) = y →
      C - 4 * δ * radius g ≤ energy w V g := by
  obtain ⟨b,rfl⟩ := as_basis he
  obtain ⟨s,hi,hj,hl⟩ := select_flag w hw V δ hδ hs ht b
  let m (i : I) (y : idx H → H) := ‖(minor (V i) (y ∘ s i)).det‖
  have hp (i) : 0 < m i b := by
    apply minor_positive
    simpa only [OrthonormalBasis.repr_apply_apply,Function.comp_apply] using hj i
  let F (y : idx H → H) : ℝ := ∑ i, w i * Real.log (m i y)
  have hc : ContinuousAt F (⇑b) := by
    unfold ContinuousAt F
    apply tendsto_finsetSum
    intro i _
    exact continuousAt_const.mul (((continuous_minor (V i) (s i)).continuousAt).log (hp i).ne')
  have hpos : ∀ᶠ y in 𝓝 (⇑b), ∀ i, 0 < m i y :=
    eventually_all.mpr fun i =>
      (continuous_minor (V i) (s i)).continuousAt.eventually (lt_mem_nhds (hp i))
  refine ⟨F b - 1,?_⟩
  filter_upwards [hpos,hc.eventually (lt_mem_nhds (sub_lt_self _ one_pos))] with y hy hf
  intro g hg
  subst y
  have h1 := hl (logs g) (radius g) (logs_antitone g) (radius_nonneg g) (logs_bounded g)
  rw [logs_total] at h1
  have h2 : (∑ i, w i * ∑ j, logs g (s i j)) + F (axis g.toLinearMap) ≤
      ∑ i, w i * Real.log (g.toLinearMap.comp (V i).subtype).normDet := by
    unfold F
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (logs_minor _ _ _ (hi i) (hy i)) (hw i)
  change F b - 1 < F (axis g.toLinearMap) at hf
  unfold energy
  linarith only [h1,h2,hf]

theorem energy_bound (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (V : I → Submodule ℂ H) (δ : ℝ) (hδ : 0 < δ)
    (hs : ∀ W : Submodule ℂ H, ∑ i, w i * (finrank ℂ (V i ⊓ W : Submodule ℂ H) : ℝ) ≤
      (finrank ℂ W : ℝ) + δ)
    (ht : (finrank ℂ H : ℝ) - δ ≤ ∑ i, w i * (finrank ℂ (V i) : ℝ)) :
    ∃ C : ℝ, ∀ g : H ≃ₗ[ℂ] H, C - 4 * δ * radius g ≤ energy w V g := by
  let P (S : Set (idx H → H)) := ∃ C : ℝ,
    ∀ g : H ≃ₗ[ℂ] H, ⇑(axis g.toLinearMap) ∈ S → C - 4 * δ * radius g ≤ energy w V g
  suffices h : P {e : idx H → H | Orthonormal ℂ e} by
    obtain ⟨C,hC⟩ := h
    exact ⟨C,fun g => hC g (axis g.toLinearMap).orthonormal⟩
  refine compact_frames.induction_on (p := P) ⟨0,fun _ h => h.elim⟩ ?_ ?_ ?_
  · rintro S T h ⟨C,hC⟩
    exact ⟨C,fun g hg => hC g (h hg)⟩
  · rintro S T ⟨A,hA⟩ ⟨B,hB⟩
    refine ⟨min A B,fun g hg => ?_⟩
    rcases hg with h|h
    · exact (sub_le_sub (min_le_left A B) le_rfl).trans (hA g h)
    · exact (sub_le_sub (min_le_right A B) le_rfl).trans (hB g h)
  intro e he
  obtain ⟨C,hC⟩ := energy_of_axes w hw V δ hδ hs ht e he
  exact ⟨_,mem_nhdsWithin_of_mem_nhds hC, C,fun g hg => hg g rfl⟩

end SynchronousBinary.Tsirelson.Weighted.Balance
