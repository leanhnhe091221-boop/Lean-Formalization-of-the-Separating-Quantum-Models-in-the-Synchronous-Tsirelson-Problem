import SynchronousBinary.Tsirelson.GapIndependentRelative

/-! A full set of algebraic coordinates defines the same relative
algebraic closure as the original independent variables. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open AlgebraicIndependent
set_option maxHeartbeats 450000

theorem independent_change {m : ℕ} {z x : Fin m → ℝ} (hz : AlgebraicIndependent ℚ z)
    (hx : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (z i)) :
    AlgebraicIndependent ℚ x ∧
      ∀ v : ℝ, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) v →
        IsAlgebraic (IntermediateField.adjoin ℚ (Set.range z)) v := by
  classical
  let M := matroid ℚ ℝ
  have hi : M.Indep (Set.range z) := (algebraicIndependent_subtype_range hz.injective).mpr hz
  have hsub : Set.range z ⊆ M.closure (Set.range x) := by
    rw [show M = matroid ℚ ℝ from rfl,matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.isAlgebraic_adjoin_iff.mp (hx i)
  have h₁ := (hz.injective.encard_range.trans (hi.encard_le_eRk_of_subset hsub)).trans_eq
    (M.eRk_closure_eq _)
  have h₂ (f : Fin m → ℝ) : (Set.range f).encard ≤ ENat.card (Fin m) := by
    rw [← Set.image_univ]
    exact (Set.encard_image_le _ _).trans_eq (Set.encard_univ _)
  constructor
  · have hcard := (h₁.trans (M.eRk_le_encard _)).antisymm (h₂ x)
    rw [Set.encard,ENat.card_eq_coe_fintype_card,ENat.card_eq_coe_fintype_card,
      Nat.cast_inj] at hcard
    have hinj : Function.Injective x := Set.rangeFactorization_injective.mp
      ((Fintype.bijective_iff_surjective_and_card _).mpr
        ⟨Set.rangeFactorization_surjective,hcard⟩).injective
    apply (algebraicIndependent_subtype_range hinj).mp
    exact (M.isRkFinite_of_finite (Set.finite_range x)).indep_of_encard_le_eRk
      ((h₂ x).trans h₁)
  have hr : M.eRk (M.closure (Set.range x)) ≤ M.eRk (Set.range z) := by
    rw [M.eRk_closure_eq,hi.eRk_eq_encard]
    exact ((M.eRk_le_encard _).trans (h₂ x)).trans hz.injective.encard_range
  have he := (M.isRkFinite_of_finite (Set.finite_range z)).closure_eq_closure_of_subset_of_eRk_ge_eRk
    hsub hr
  rw [M.closure_closure] at he
  intro v hv
  have hs : v ∈ M.closure (Set.range x) := by
    rw [show M = matroid ℚ ℝ from rfl,matroid_closure_eq]
    exact IntermediateField.isAlgebraic_adjoin_iff.mp hv
  rw [← he,show M = matroid ℚ ℝ from rfl,matroid_closure_eq] at hs
  exact IntermediateField.isAlgebraic_adjoin_iff.mpr hs

theorem independent_reciprocal {z : Fin 8 → ℝ} (hz : AlgebraicIndependent ℚ z) :
    AlgebraicIndependent ℚ (fun i => (z i)⁻¹) := by
  refine (independent_change (x := fun i => (z i)⁻¹) hz ?_).1
  intro i
  let K := IntermediateField.adjoin ℚ (Set.range (fun i => (z i)⁻¹))
  have hi : (z i)⁻¹ ∈ K := IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  exact isAlgebraic_algebraMap (A := ℝ) (⟨z i,by simpa using K.inv_mem hi⟩ : K)

end SynchronousBinary.Tsirelson.Word
