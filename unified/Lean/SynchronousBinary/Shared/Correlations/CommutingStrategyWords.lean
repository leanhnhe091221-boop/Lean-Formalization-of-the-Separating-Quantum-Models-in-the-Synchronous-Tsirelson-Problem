import SynchronousBinary.Definitions.CommutingStrategy
import SynchronousBinary.Shared.Traces.TracialWordInput
import SynchronousBinary.Shared.Projections.ProjectionSynchrony

/-! Synchrony moves generators across the vector state and produces all tracial word moments. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.CommutingStrategy
open FourWordSpan TracialWords
open scoped ComplexOrder
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma vectorState_apply (Ω : H) (T : H →L[ℂ] H) : vectorState Ω T=inner ℂ Ω (T Ω) := rfl

lemma vectorState_one (Ω : H) (hΩ : ‖Ω‖=1) : vectorState Ω 1=1 := by
  change inner ℂ Ω Ω=1
  simp [inner_self_eq_norm_sq_to_K,hΩ]

lemma synchronous_vectors (E F : ι → H →L[ℂ] H) (Ω : H)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i))
    (hs : ∀ i a b, a≠b → table E F Ω i i a b=0) : ∀ i, E i Ω=F i Ω := by
  intro i
  have h₁ := hs i true false (by decide)
  have h₂ := hs i false true (by decide)
  have hn := GrowthAnalysis.projection_discrepancy_sq (E i) (F i)
    ((ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection).mp (hE i))
    ((ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection).mp (hF i)) Ω
  simp [table,outcome,mul_sub,sub_mul] at h₁ h₂
  simp only [inner_sub_right,Complex.sub_re] at h₁ h₂
  have hsym (x y : H) : (inner ℂ x y).re=(inner ℂ y x).re := inner_re_symm (𝕜 := ℂ) x y
  rw [hsym (E i Ω) Ω,hsym (F i Ω) Ω,hsym ((E i*F i) Ω) Ω] at hn
  simp only [mul_apply_eq_comp] at hn
  have hz : ‖E i Ω-F i Ω‖=0 := by nlinarith [norm_nonneg (E i Ω-F i Ω)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

omit [CompleteSpace H] in
lemma bob_commutes_word (E F : ι → H →L[ℂ] H)
    (hc : ∀ i j, Commute (E i) (F j)) (i : ι) (w : List ι) :
    Commute (F i) (wordValue E w) := by
  induction w with
  | nil => exact Commute.one_right _
  | cons j w ih => exact (hc j i).symm.mul_right ih

lemma vectorState_generator_cyclic (E F : ι → H →L[ℂ] H) (Ω : H)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i))
    (hc : ∀ i j, Commute (E i) (F j)) (hs : ∀ i, E i Ω=F i Ω)
    (i : ι) (w : List ι) :
    vectorState Ω (E i*wordValue E w)=vectorState Ω (wordValue E w*E i) := by
  change inner ℂ Ω (E i (wordValue E w Ω))=inner ℂ Ω (wordValue E w (E i Ω))
  have he := (hE i).isSelfAdjoint
  have hf := (hF i).isSelfAdjoint
  have hleft := (E i).adjoint_inner_left (wordValue E w Ω) Ω
  have hright := (F i).adjoint_inner_left (wordValue E w Ω) Ω
  change inner ℂ (star (E i) Ω) (wordValue E w Ω)=_ at hleft
  change inner ℂ (star (F i) Ω) (wordValue E w Ω)=_ at hright
  rw [he.star_eq] at hleft
  rw [hf.star_eq] at hright
  rw [← hleft,hs i,hright]
  have hcomm := congrArg (fun T : H →L[ℂ] H => T Ω) (bob_commutes_word E F hc i w).eq
  change F i (wordValue E w Ω)=wordValue E w (F i Ω) at hcomm
  rw [hcomm]

lemma vectorState_words_cyclic (E F : ι → H →L[ℂ] H) (Ω : H)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i))
    (hc : ∀ i j, Commute (E i) (F j)) (hs : ∀ i, E i Ω=F i Ω)
    (u v : List ι) : vectorState Ω (wordValue E (u++v))=vectorState Ω (wordValue E (v++u)) := by
  induction u generalizing v with
  | nil => simp
  | cons i u ih =>
    calc
      _=vectorState Ω (wordValue E ((u++v)++[i])) := by
        simpa [wordValue, List.map_append, mul_assoc] using vectorState_generator_cyclic E F Ω hE hF hc hs i (u++v)
      _=vectorState Ω (wordValue E ((v++[i])++u)) := by
        simpa only [List.append_assoc] using ih (v++[i])
      _=_ := by simp only [List.append_assoc,List.singleton_append]

theorem isTracialWordState_of_synchronous (E F : ι → H →L[ℂ] H) (Ω : H) (hΩ : ‖Ω‖=1)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i))
    (hc : ∀ i j, Commute (E i) (F j))
    (hs : ∀ i a b, a≠b → table E F Ω i i a b=0) :
    IsTracialWordState (fun w => vectorState Ω (wordValue E w)) := by
  have hv := synchronous_vectors E F Ω hE hF hs
  constructor
  · simpa [wordValue] using vectorState_one Ω hΩ
  · intro w
    rw [wordValue_reverse E (fun i => (hE i).isSelfAdjoint),map_star]
  · exact vectorState_words_cyclic E F Ω hE hF hc hv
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

end SynchronousBinary.CommutingStrategy
