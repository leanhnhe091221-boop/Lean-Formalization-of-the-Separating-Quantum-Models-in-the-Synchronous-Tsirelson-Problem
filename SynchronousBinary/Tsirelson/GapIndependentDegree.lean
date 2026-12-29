import SynchronousBinary.Tsirelson.GapIndependentRelativeRank
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! The single transcendental dilation does not change the degree of an
algebraic element over the field of relative gaps. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word

open IntermediateField Polynomial
set_option maxHeartbeats 480000

private theorem irreducible_map_ratfunc {K : Type*} [Field K]
    {p : Polynomial K} (hp : Irreducible p) (hm : p.Monic) :
    Irreducible (p.map (algebraMap K (RatFunc K))) := by
  have h : Irreducible (p.map C) := by
    rw [← Bivariate.swap_C, MulEquiv.irreducible_iff]
    exact (Polynomial.prime_C_iff.mpr hp.prime).irreducible
  rw [IsScalarTower.algebraMap_eq K K[X] (RatFunc K), ← Polynomial.map_map,
    ← Monic.irreducible_iff_irreducible_map_fraction_map (hm.map _)]
  exact h

theorem transcendental_minpoly_degree {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x θ : L} (hx : Transcendental K x) (hθ : IsAlgebraic K θ) :
    (minpoly K θ).natDegree = (minpoly K⟮x⟯ θ).natDegree := by
  let p := minpoly K θ
  have hm : p.Monic := minpoly.monic hθ.isIntegral
  have hi : Irreducible (p.map (algebraMap K K⟮x⟯)) := by
    let e := RatFunc.algEquivOfTranscendental x hx
    have hmap : (p.map (algebraMap K (RatFunc K))).mapEquiv e.toRingEquiv =
        p.map (algebraMap K K⟮x⟯) := by
      rw [Polynomial.mapEquiv_apply, Polynomial.map_map]
      congr 1
      exact RingHom.ext e.commutes
    rw [← hmap, MulEquiv.irreducible_iff]
    exact irreducible_map_ratfunc (minpoly.irreducible hθ.isIntegral) hm
  have hv : aeval θ (p.map (algebraMap K K⟮x⟯)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    exact minpoly.aeval _ _
  rw [← minpoly.eq_of_irreducible_of_monic hi hv (hm.map _), Polynomial.natDegree_map]

theorem relativeField_adjoin_dilation {z : Fin 8 → ℝ} (hz : z 7 ≠ 0) :
    (IntermediateField.adjoin (relativeField z) {z 7}).restrictScalars ℚ =
      IntermediateField.adjoin ℚ (Set.range fun i => (z i)⁻¹) := by
  refine (IntermediateField.restrictScalars_adjoin_eq_sup ℚ (relativeField z) {z 7}).trans ?_
  let F := IntermediateField.adjoin ℚ (Set.range fun i => (z i)⁻¹)
  have hf (i) : z i ∈ F := by
    have h : (z i)⁻¹ ∈ F := IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
    simpa only [inv_inv] using F.inv_mem h
  apply le_antisymm
  · refine sup_le ?_ (IntermediateField.adjoin_simple_le_iff.mpr (hf 7))
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact F.div_mem (hf 7) (hf i)
  · let L := relativeField z ⊔ IntermediateField.adjoin ℚ {z 7}
    have h7 : z 7 ∈ L := IntermediateField.adjoin_simple_le_iff.mp le_sup_right
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    have hi : z 7 / z i ∈ relativeField z :=
      IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
    have h : z 7 / z i ∈ L := (le_sup_left : relativeField z ≤ L) hi
    have hi' := L.div_mem h7 h
    rw [div_div_cancel₀ hz] at hi'
    exact L.inv_mem hi'

theorem relative_minpoly_degree {z : Fin 8 → ℝ} (hz : AlgebraicIndependent ℚ z)
    {θ : ℝ} (hθ : IsAlgebraic (relativeField z) θ) :
    (minpoly (relativeField z) θ).natDegree =
      (minpoly (IntermediateField.adjoin ℚ (Set.range fun i => (z i)⁻¹)) θ).natDegree := by
  rw [← relativeField_adjoin_dilation (hz.ne_zero 7)]
  exact transcendental_minpoly_degree (relative_transcendental hz) hθ

end SynchronousBinary.Tsirelson.Word
