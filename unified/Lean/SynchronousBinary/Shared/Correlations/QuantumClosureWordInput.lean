import SynchronousBinary.Shared.Correlations.ApproximateSynchrony
import SynchronousBinary.Shared.Correlations.QuantumClosureWordDefinitions
import SynchronousBinary.Shared.Correlations.FiniteTensorCommuting

/-! Every finite quantum strategy supplies bounded word witnesses, without synchrony. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open CommutingStrategy FourWordSpan TracialWords
open scoped ComplexOrder
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem compatibleWordTable_of_strategy (E F : ι → H →L[ℂ] H) (Ω : H) (hΩ : ‖Ω‖=1)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i))
    (hc : ∀ i j, Commute (E i) (F j)) :
    CompatibleWordTable (fun w => vectorState Ω (wordValue E w)) (table E F Ω) := by
  constructor
  · simpa [wordValue] using vectorState_one Ω hΩ
  · intro w
    rw [wordValue_reverse E (fun i => (hE i).isSelfAdjoint),map_star]
  · intro u v i
    simp only [wordValue_append]
    have hi : E i*E i=E i := (hE i).isIdempotentElem
    simp [wordValue,hi]
  · intro p
    rw [pairing_trace (vectorState Ω) E (fun i => (hE i).isSelfAdjoint)]
    exact (Complex.nonneg_iff.mp ((vectorState Ω).map_nonneg (star_mul_self_nonneg _))).1
  · intro w
    exact (normalized_positive_map_norm_le (vectorState Ω) (vectorState_one Ω hΩ) _).trans
      (projection_word_norm_le E hE w)
  · exact generator_cyclic_error E F Ω hΩ hE hF hc
  · exact table_word_error E F Ω hΩ hE hF
  · intro i j a b
    change |(vectorState Ω (outcome (E i) a*outcome (F j) b)).re| ≤ 1
    calc
      _ ≤ ‖vectorState Ω (outcome (E i) a*outcome (F j) b)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖outcome (E i) a*outcome (F j) b‖ :=
        normalized_positive_map_norm_le (vectorState Ω) (vectorState_one Ω hΩ) _
      _ ≤ ‖outcome (E i) a‖*‖outcome (F j) b‖ := norm_mul_le _ _
      _ ≤ 1 := by
        simpa using mul_le_mul (outcome_projection (E i) (hE i) a).norm_le
          (outcome_projection (F j) (hF j) b).norm_le (norm_nonneg _) zero_le_one

theorem finiteTensorRealizable_word_witness {p : Table ι} (hp : FiniteTensorRealizable p) :
    ∃ f, CompatibleWordTable f p := by
  rcases hp with ⟨d,e,_,_,E,F,ψ,hE,hF,hψ,rfl⟩
  have h := tensor_commuting_realization E F ψ hE hF
  rcases h with ⟨A,B,hA,hB,hc,ht⟩
  rw [←ht]
  exact ⟨_,compatibleWordTable_of_strategy A B ψ hψ hA hB hc⟩

end SynchronousBinary.QuantumCorrelations
