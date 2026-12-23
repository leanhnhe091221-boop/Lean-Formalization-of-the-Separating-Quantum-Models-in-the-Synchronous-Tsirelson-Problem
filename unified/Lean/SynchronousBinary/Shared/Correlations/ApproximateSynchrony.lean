import SynchronousBinary.Shared.Correlations.CommutingStrategyTable
import SynchronousBinary.Shared.Traces.TracialMomentCompactness

/-! Quantitative word estimates for strategies which need not be synchronous. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.CommutingStrategy
open FourWordSpan TracialWords
open scoped ComplexOrder
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def synchronyError (p : Table ι) (i : ι) : ℝ :=
  Real.sqrt (p i i true false+p i i false true)

lemma synchronyError_eq (E F : ι → H →L[ℂ] H) (Ω : H)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i)) (i : ι) :
    synchronyError (table E F Ω) i=‖E i Ω-F i Ω‖ := by
  have hn := GrowthAnalysis.projection_discrepancy_sq (E i) (F i)
    ((ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection).mp (hE i))
    ((ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection).mp (hF i)) Ω
  have hsym (x y : H) : (inner ℂ x y).re=(inner ℂ y x).re := inner_re_symm (𝕜 := ℂ) x y
  rw [hsym (E i Ω) Ω,hsym (F i Ω) Ω,hsym ((E i*F i) Ω) Ω] at hn
  unfold synchronyError
  have he : table E F Ω i i true false+table E F Ω i i false true=‖E i Ω-F i Ω‖^2 := by
    simp [table,outcome,mul_sub,sub_mul,inner_sub_right,Complex.sub_re] at *
    linarith
  rw [he,Real.sqrt_sq (norm_nonneg _)]

lemma outcome_projection (P : H →L[ℂ] H) (hP : IsStarProjection P) (a : Bool) :
    IsStarProjection (outcome P a) := by
  cases a
  · exact hP.one_sub
  · exact hP

lemma word_apply_norm_le (E : ι → H →L[ℂ] H) (hE : ∀ i, IsStarProjection (E i))
    (w : List ι) (x : H) : ‖wordValue E w x‖ ≤ ‖x‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans (by
    simpa using mul_le_mul_of_nonneg_right (projection_word_norm_le E hE w) (norm_nonneg x))

lemma generator_cyclic_error (E F : ι → H →L[ℂ] H) (Ω : H) (hΩ : ‖Ω‖=1)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i))
    (hc : ∀ i j, Commute (E i) (F j)) (i : ι) (w : List ι) :
    ‖vectorState Ω (wordValue E (i::w))-vectorState Ω (wordValue E (w++[i]))‖ ≤
      2*synchronyError (table E F Ω) i := by
  rw [synchronyError_eq E F Ω hE hF]
  let W := wordValue E w
  have he := (E i).adjoint_inner_left (W Ω) Ω
  have hf := (F i).adjoint_inner_left (W Ω) Ω
  change inner ℂ (star (E i) Ω) (W Ω)=_ at he
  change inner ℂ (star (F i) Ω) (W Ω)=_ at hf
  rw [(hE i).isSelfAdjoint.star_eq] at he
  rw [(hF i).isSelfAdjoint.star_eq] at hf
  have hcomm := congrArg (fun T : H →L[ℂ] H => T Ω) (bob_commutes_word E F hc i w).eq
  change F i (W Ω)=W (F i Ω) at hcomm
  have hid : vectorState Ω (wordValue E (i::w))-vectorState Ω (wordValue E (w++[i]))=
      inner ℂ (E i Ω-F i Ω) (W Ω)+inner ℂ Ω (W (F i Ω-E i Ω)) := by
    simp only [wordValue,List.map_cons,List.prod_cons,List.map_append,List.prod_append,
      vectorState_apply,mul_apply_eq_comp]
    change inner ℂ Ω (E i (W Ω))-inner ℂ Ω (W (E i Ω))=_
    rw [inner_sub_left,map_sub,inner_sub_right,←he,←hcomm,←hf]
    ring
  rw [hid]
  have hw := word_apply_norm_le E hE w Ω
  have hd := word_apply_norm_le E hE w (F i Ω-E i Ω)
  calc
    _ ≤ ‖inner ℂ (E i Ω-F i Ω) (W Ω)‖+‖inner ℂ Ω (W (F i Ω-E i Ω))‖ := norm_add_le _ _
    _ ≤ ‖E i Ω-F i Ω‖*‖W Ω‖+‖Ω‖*‖W (F i Ω-E i Ω)‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ 2*‖E i Ω-F i Ω‖ := by
      rw [hΩ] at *
      rw [norm_sub_rev] at hd
      nlinarith [mul_le_mul_of_nonneg_left hw (norm_nonneg (E i Ω-F i Ω))]

lemma table_word_error (E F : ι → H →L[ℂ] H) (Ω : H) (hΩ : ‖Ω‖=1)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i))
    (i j : ι) (a b : Bool) :
    |table E F Ω i j a b-binaryTable (wordMoments (fun w => vectorState Ω (wordValue E w))) i j a b| ≤
      synchronyError (table E F Ω) j := by
  have ht := projection_table_identity (vectorState Ω).toLinearMap (vectorState_one Ω hΩ) E
    (fun i => (hE i).isIdempotentElem.eq) i j a b
  have hm : wordMoments (fun w => vectorState Ω (wordValue E w))=
      fun i j => (vectorState Ω (E i*E j)).re := by ext i j; simp [wordMoments,wordValue]
  change (vectorState Ω (outcome (E i) a*outcome (E j) b)).re=
    binaryTable (fun i j => (vectorState Ω (E i*E j)).re) i j a b at ht
  rw [hm,←ht,synchronyError_eq E F Ω hE hF]
  change |(inner ℂ Ω (outcome (E i) a (outcome (F j) b Ω))).re-
    (inner ℂ Ω (outcome (E i) a (outcome (E j) b Ω))).re| ≤ _
  rw [←Complex.sub_re,←inner_sub_right,←map_sub]
  have hb : ‖outcome (F j) b Ω-outcome (E j) b Ω‖=‖E j Ω-F j Ω‖ := by
    cases b <;> simp [outcome,norm_sub_rev]
  have hop := (outcome_projection (E i) (hE i) a).norm_le
  calc
    _ ≤ ‖inner ℂ Ω (outcome (E i) a (outcome (F j) b Ω-outcome (E j) b Ω))‖ := Complex.abs_re_le_norm _
    _ ≤ ‖Ω‖*‖outcome (E i) a (outcome (F j) b Ω-outcome (E j) b Ω)‖ := norm_inner_le_norm _ _
    _ ≤ ‖E j Ω-F j Ω‖ := by
      rw [hΩ,one_mul]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by
        simpa [hb] using mul_le_mul_of_nonneg_right hop (norm_nonneg (outcome (F j) b Ω-outcome (E j) b Ω)))

end SynchronousBinary.CommutingStrategy
