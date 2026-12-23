import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite-dimensional compact convex hulls

Carathéodory bounds the number of terms. For each possible cardinality,
the weighted-sum map is continuous on a compact product.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Module Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma card_bound {ι : Type*} [Fintype ι] {z : ι → E} (hz : AffineIndependent ℝ z) :
    Fintype.card ι ≤ finrank ℝ E + 1 := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    obtain ⟨i⟩ := h
    have hl := ((affineIndependent_iff_linearIndependent_vsub ℝ z i).mp hz).fintype_card_le_finrank
    have he : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by
      rw [Fintype.card_subtype_compl (· = i)]
      simp
    rw [he] at hl
    omega

private def mixtures (s : Set E) (n : ℕ) : Set E :=
  (fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i) ''
    (stdSimplex ℝ (Fin n) ×ˢ {z : Fin n → E | ∀ i, z i ∈ s})

omit [FiniteDimensional ℝ E] in
private lemma mixtures_compact {s : Set E} (hs : IsCompact s) (n : ℕ) :
    IsCompact (mixtures s n) := by
  apply ((isCompact_stdSimplex ℝ (Fin n)).prod
    (isCompact_pi_infinite (fun _ : Fin n => hs))).image
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)

lemma compact_convexHull {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  have he : convexHull ℝ s = ⋃ n : Fin (finrank ℝ E + 2), mixtures s n.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι,hι,z,w,hz,hi,hw,ho,hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      apply mem_iUnion.mpr
      refine ⟨⟨Fintype.card ι, Nat.lt_succ_of_le (card_bound hi)⟩, (w ∘ e,z ∘ e),
        ⟨⟨fun i => (hw _).le, (Equiv.sum_comp e w).trans ho⟩, fun i => hz ⟨_,rfl⟩⟩, ?_⟩
      exact (Equiv.sum_comp e (fun i => w i • z i)).trans hx
    · intro hx
      obtain ⟨n,⟨w,z⟩,⟨⟨hw,ho⟩,hz⟩,hx⟩ := mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype w z hw ho hz hx
  rw [he]
  exact isCompact_iUnion fun n => mixtures_compact hs n.val

end SynchronousBinary.FourExact
