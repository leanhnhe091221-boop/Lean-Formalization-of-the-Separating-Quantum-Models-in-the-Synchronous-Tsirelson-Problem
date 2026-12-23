import SynchronousBinary.Four.Approximation.FourAssociatedGradedDefinitions
import SynchronousBinary.Four.Approximation.FourFiltration
import SynchronousBinary.Four.Approximation.FourRelationMatrix
import SynchronousBinary.Four.Approximation.FourHomogeneousQuotient

/-! The paper's graded dimension inequality for every natural degree. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.FourGraded
open FourWordSpan
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

theorem associatedWordDegree_zero_finrank (P : Fin 4 → A) :
    Module.finrank K (AssociatedWordDegree (K := K) P 0) =
      Module.finrank K (wordSpace (K := K) P 0) := by
  have h := Submodule.finrank_quotient_add_finrank (R := K)
    (M := wordSpace (K := K) P 0)
    ((lowerWordSpace (K := K) P 0).comap (wordSpace (K := K) P 0).subtype)
  have hz : (lowerWordSpace (K := K) P 0).comap
      (wordSpace (K := K) P 0).subtype = ⊥ := by
    rw [lowerWordSpace, Submodule.comap_bot, Submodule.ker_subtype]
  have hf : Module.finrank K ((lowerWordSpace (K := K) P 0).comap
      (wordSpace (K := K) P 0).subtype) = 0 := by rw [hz, finrank_bot]
  simpa only [hf, add_zero] using h

theorem associatedWordDegree_succ_finrank (P : Fin 4 → A) (k : ℕ) :
    Module.finrank K (AssociatedWordDegree (K := K) P (k+1)) =
      Module.finrank K (newDirections (K := K) P k) := by
  let S := wordSpace (K := K) P k
  let T := wordSpace (K := K) P (k+1)
  let f : T →ₗ[K] (A ⧸ S) := S.mkQ.comp T.subtype
  have hk : LinearMap.ker f = S.comap T.subtype := by
    simp only [f, LinearMap.ker_comp, Submodule.ker_mkQ]
  have hr : LinearMap.range f = newDirections (K := K) P k := by
    simp only [f, LinearMap.range_comp, Submodule.range_subtype, newDirections, S, T]
  have h := f.quotKerEquivRange.finrank_eq
  rw [hk, hr] at h
  exact h

theorem associated_word_degree_dimension_le (P : Fin 4 → A)
    (hP : ∀ i, P i * P i = P i) (c : Fin 4 → Fin 4 → K)
    (hc : ∀ i, Commute (P i) (∑ j, c i j • P j)) (k : ℕ) :
    Module.finrank K (AssociatedWordDegree (K := K) P k) ≤
      Module.finrank K (universalDegree c k) := by
  rw [← degreeQuotient_finrank_universal]
  cases k with
  | zero =>
    rw [associatedWordDegree_zero_finrank, degreeQuotient_low_degree _ 0 (by omega)]
    simpa using wordSpace_zero_finrank_le (K := K) P
  | succ k =>
    rw [associatedWordDegree_succ_finrank]
    exact associated_graded_dimension_le P hP c hc k

end SynchronousBinary.FourGraded
