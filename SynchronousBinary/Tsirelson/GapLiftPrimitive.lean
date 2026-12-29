import SynchronousBinary.Tsirelson.PermuteLift
import SynchronousBinary.Tsirelson.WordCoordinateMinor
import SynchronousBinary.Tsirelson.GapIndependentTower

/-! A primitive element polynomial in the normalized coordinates, scaled by
any rational function of the reciprocal gaps, admits one common sample function. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.GapChart

open MvPolynomial
variable {κ : Type*} {T : GapChart κ} {z : GapVector}

private theorem exists_parameter_lift {x : ℝ} (hx : x ∈ parameterField (invGaps z)) :
    ∃ f, T.Lifts z x f := by
  obtain ⟨P,Q,hQ,hP⟩ := parameter_fraction _ x hx
  let N : MvPolynomial (Fin 8 ⊕ FunctionIndex κ) ℚ := rename Sum.inl P
  refine ⟨fun p H => T.jointEval p H N / (evalAt p Q : ℝ), Q, N, hQ, ?_, ?_⟩
  · unfold N
    rw [aeval_rename]
    exact hP
  · intro p H hs
    exact (div_mul_cancel₀ _ (by exact_mod_cast hs.2.2.1 : (evalAt p Q : ℝ) ≠ 0)).symm

private theorem exists_coordinate_lift (i : FunctionIndex κ) :
    ∃ f, T.Lifts z (T.normalized z i) f := by
  refine ⟨fun p H => T.normalized (selectedVector p H) i, 1, X (Sum.inr i),
    by simp, ?_, ?_⟩
  · simp
  · intro p H _
    simp [jointEval]

theorem exists_lift (hi : AlgebraicIndependent ℚ z)
    {θ : ℝ} (hθ : θ ∈ Algebra.adjoin (relativeField z) (Set.range (T.normalized z)))
    {b : ℝ} (hb : b ∈ parameterField (invGaps z)) :
    ∃ f, T.Lifts z (b * θ) f := by
  obtain ⟨f,hf⟩ := exists_parameter_lift (T := T) hb
  suffices ∃ g, T.Lifts z θ g by
    obtain ⟨g,hg⟩ := this
    exact ⟨_, hf.mul hg⟩
  refine Algebra.adjoin_induction (p := fun x _ => ∃ g, T.Lifts z x g) ?_ ?_ ?_ ?_ hθ
  · rintro _ ⟨i,rfl⟩
    exact exists_coordinate_lift i
  · intro r
    exact exists_parameter_lift (relative_field_le hi r r.property)
  · rintro _ _ _ _ ⟨g,hg⟩ ⟨k,hk⟩
    exact ⟨_, hg.add hk⟩
  · rintro _ _ _ _ ⟨g,hg⟩ ⟨k,hk⟩
    exact ⟨_, hg.mul hk⟩

end SynchronousBinary.Tsirelson.Word.GapChart
