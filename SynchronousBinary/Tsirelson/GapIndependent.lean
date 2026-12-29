import SynchronousBinary.FourGenericWeights
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Fin.Tuple.Basic

/-! Appendix A.1. A common translation costs at most one transcendence
degree. This lets us extract independent gaps directly from independent
ordinary trace powers, without solving for individual eigenvalues. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA
open Set AlgebraicIndependent
variable {m : ℕ}

theorem extend_independent {x : Fin m → ℝ} (hx : AlgebraicIndependent ℚ x) :
    ∃ t : ℝ, AlgebraicIndependent ℚ (Fin.snoc x t : Fin (m+1) → ℝ) := by
  obtain ⟨y,hy⟩ := (FourGraded.algebraically_independent_real_dense (m+1)).nonempty
  change AlgebraicIndependent ℚ y at hy
  have hx' : (matroid ℚ ℝ).Indep (Set.range x) :=
    (algebraicIndependent_subtype_range hx.injective).mpr hx
  have hy' : (matroid ℚ ℝ).Indep (Set.range y) :=
    (algebraicIndependent_subtype_range hy.injective).mpr hy
  have hlt : (Set.range x).encard < (Set.range y).encard := by
    apply lt_of_lt_of_le _ hy.injective.encard_range
    rw [← Set.image_univ, hx.injective.encard_image, Set.encard_univ]
    simp only [ENat.card_eq_coe_fintype_card,Fintype.card_fin,Nat.cast_lt,Nat.lt_succ_self]
  obtain ⟨t,⟨_,ht⟩,hi⟩ := hx'.exists_insert_of_encard_lt hy' hlt
  refine ⟨t,(algebraicIndependent_subtype_range (Fin.snoc_injective_of_injective
    hx.injective ht)).mp ?_⟩
  apply hi.subset
  rintro _ ⟨i,rfl⟩
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simp

variable {L : Type} [Field L] [CharZero L] {ι : Type} [Fintype ι]

theorem independent_gaps_of_moments (e : ι → L) (b : ι) (t : L) (k : Fin (m+1) → ℕ)
    (h : AlgebraicIndependent ℚ (fun j => ∑ i, (e i + t) ^ k j)) :
    ∃ f : Option (Fin m) → ι, f none = b ∧ Function.Injective f ∧
      AlgebraicIndependent ℚ (fun j => e (f (some j)) - e (f none)) := by
  classical
  let M := matroid ℚ L
  let D := Set.range (fun i => e i - e b)
  let T := insert (e b + t) D
  let v := fun j => ∑ i, (e i + t) ^ k j
  have hv : M.Indep (Set.range v) := (algebraicIndependent_subtype_range h.injective).mpr h
  have hsub : Set.range v ⊆ M.closure T := by
    rw [show M = matroid ℚ L from rfl, matroid_closure_eq]
    rintro _ ⟨j,rfl⟩
    have hvj : v j ∈ Algebra.adjoin ℚ T := by
      apply Subalgebra.sum_mem
      intro i _
      apply Subalgebra.pow_mem
      rw [show e i + t = e i - e b + (e b + t) by abel]
      exact Subalgebra.add_mem _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _
        (Set.mem_range_self (f := fun i => e i - e b) i)))
        (Algebra.subset_adjoin (Set.mem_insert ..))
    exact isAlgebraic_algebraMap (⟨v j,hvj⟩ : Algebra.adjoin ℚ T)
  obtain ⟨B,hB⟩ := M.exists_isBasis D
  let _ : Fintype B := (Set.finite_range _ |>.subset hB.subset).fintype
  have hcard : Fintype.card (Fin m) ≤ Fintype.card B := by
    have hle := hv.encard_le_eRk_of_subset hsub
    rw [M.eRk_closure_eq] at hle
    have hle' := hle.trans (M.eRk_insert_le_add_one (e b + t) D)
    rw [hB.eRk_eq_encard] at hle'
    have hvi : Function.Injective v := h.injective
    replace hle' := hvi.encard_range.trans hle'
    rw [Set.encard, ENat.card_eq_coe_fintype_card,
      ENat.card_eq_coe_fintype_card,Fintype.card_fin,← Nat.cast_one (R := ENat),
      ← Nat.cast_add,Nat.cast_le] at hle'
    rw [Fintype.card_fin]
    exact Nat.le_of_succ_le_succ hle'
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hi : AlgebraicIndependent ℚ (fun j => (g j).val) :=
    (show AlgebraicIndependent ℚ (fun z : B => z.val) from hB.indep).comp g g.injective
  have hrep (j : Fin m) : ∃ i, e i - e b = (g j).val := hB.subset (g j).property
  choose r hr using hrep
  have hi' : AlgebraicIndependent ℚ (fun j => e (r j) - e b) := by
    simp_rw [hr]; exact hi
  refine ⟨(fun x => Option.elim x b r),rfl,?_,hi'⟩
  rintro (_|i) (_|j) he
  · rfl
  · exact (hi'.ne_zero j (by rw [show r j = b from he.symm,sub_self])).elim
  · exact (hi'.ne_zero i (by rw [show r i = b from he,sub_self])).elim
  · exact congrArg some (hi'.injective (by rw [show r i = r j from he]))

end SynchronousBinary.Tsirelson.AppendixA
