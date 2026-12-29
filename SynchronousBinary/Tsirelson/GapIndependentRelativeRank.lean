import SynchronousBinary.Tsirelson.GapIndependentChange
import SynchronousBinary.Tsirelson.GapIndependentSplit

/-! Independent ratio coordinates and the remaining transcendental
dilation variable. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word

def relativeCoords (z : Fin 8 → ℝ) : Fin 7 → ℝ := fun i => z 7 / z i.castSucc

theorem relativeField_eq (z : Fin 8 → ℝ) (hz : z 7 ≠ 0) :
    relativeField z = IntermediateField.adjoin ℚ (Set.range (relativeCoords z)) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    induction i using Fin.lastCases with
    | last => change z 7 / z 7 ∈ _; rw [div_self hz]; exact one_mem _
    | cast j => exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self i.castSucc)

theorem relative_snoc {z : Fin 8 → ℝ} (hz : AlgebraicIndependent ℚ z) :
    AlgebraicIndependent ℚ (Fin.snoc (relativeCoords z) (z 7) : Fin 8 → ℝ) := by
  let w : Fin 8 → ℝ := Fin.snoc (relativeCoords z) (z 7)
  let K := IntermediateField.adjoin ℚ (Set.range w)
  have hw (i) : w i ∈ K := IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  have h7 : z 7 ∈ K := by
    have h := hw (Fin.last 7)
    unfold w at h
    rwa [Fin.snoc_last] at h
  have hmem (i) : z i ∈ K := by
    induction i using Fin.lastCases with
    | last => exact h7
    | cast j =>
      have h := hw j.castSucc
      unfold w at h
      rw [Fin.snoc_castSucc] at h
      change z 7 / z j.castSucc ∈ K at h
      have h' := K.div_mem h7 h
      rwa [div_div_cancel₀ (hz.ne_zero 7)] at h'
  exact (independent_change (x := w) hz
    (fun i => isAlgebraic_algebraMap (A := ℝ) (⟨_,hmem i⟩ : K))).1

theorem relative_independent {z : Fin 8 → ℝ} (hz : AlgebraicIndependent ℚ z) :
    AlgebraicIndependent ℚ (fun i : Fin 7 => z 7 / z i.castSucc) := by
  change AlgebraicIndependent ℚ (relativeCoords z)
  simpa only [Function.comp_def,Fin.snoc_castSucc] using
    (relative_snoc hz).comp Fin.castSucc (Fin.castSucc_injective 7)


private theorem snoc_transcendental {w : Fin 8 → ℝ} (hw : AlgebraicIndependent ℚ w)
    {y : Fin 7 → ℝ} {a : ℝ} (hy : ∀ i : Fin 7, w i.castSucc = y i)
    (ha : w (Fin.last 7) = a) :
    Transcendental (IntermediateField.adjoin ℚ (Set.range y)) a := by
  have h := AppendixA.transcendental_next w hw (by decide : 7 < 8)
  have he : (fun i : Fin 7 => w (Fin.castLE (by decide : 7 ≤ 8) i)) = y := funext hy
  have he' : w ⟨7,by decide⟩ = a := ha
  rw [he,he'] at h
  exact h

theorem relative_transcendental {z : Fin 8 → ℝ} (hz : AlgebraicIndependent ℚ z) :
    Transcendental (relativeField z) (z 7) := by
  rw [relativeField_eq z (hz.ne_zero 7)]
  apply snoc_transcendental (relative_snoc hz)
  · exact fun i => Fin.snoc_castSucc _ _ i
  · exact Fin.snoc_last _ _

end SynchronousBinary.Tsirelson.Word
