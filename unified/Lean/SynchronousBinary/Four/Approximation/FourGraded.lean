import SynchronousBinary.Four.Approximation.FourGradedDefinitions
import Mathlib.Data.Fintype.Vector
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Degree-wise homogeneous relations and the projection word filtration.
Formal words are finitely supported coefficient vectors on lists. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.FourGraded
open FourWordSpan

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

@[simp] theorem formalEval_letter (P : Fin 4 → A) (w : List (Fin 4)) :
    formalEval (K := K) P (letterWord K w) = wordValue P w := by
  simp [formalEval, letterWord]

@[simp] theorem wordValue_append (P : Fin 4 → A) (u v : List (Fin 4)) :
    wordValue P (u++v) = wordValue P u * wordValue P v := by
  simp [wordValue]

theorem letter_mem_homogeneous (w : List (Fin 4)) :
    letterWord K w ∈ homogeneousSpace K w.length :=
  Submodule.subset_span ⟨w,rfl,rfl⟩

instance homogeneous_finiteDimensional (k : ℕ) :
    FiniteDimensional K (homogeneousSpace K k) := by
  apply FiniteDimensional.span_of_finite
  have he : {p : FormalWords K | ∃ w : List (Fin 4), w.length=k ∧ p=letterWord K w} =
      Set.range (fun w : List.Vector (Fin 4) k => letterWord K w.val) := by
    ext p
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨⟨w,hw⟩,rfl⟩
    · rintro ⟨w,rfl⟩
      exact ⟨w.val,w.property,rfl⟩
  rw [he]
  exact Set.finite_range _

theorem homogeneous_eq_supported (k : ℕ) :
    homogeneousSpace K k = Finsupp.supported K K {w : List (Fin 4) | w.length=k} := by
  rw [Finsupp.supported_eq_span_single]
  unfold homogeneousSpace
  congr 1
  ext p
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w,hw,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w,hw,rfl⟩

def homogeneousCoefficients (k : ℕ) :
    homogeneousSpace K k ≃ₗ[K] (List.Vector (Fin 4) k →₀ K) :=
  (LinearEquiv.ofEq _ _ (homogeneous_eq_supported (K := K) k)).trans
    (Finsupp.supportedEquivFinsupp (R := K) {w : List (Fin 4) | w.length=k})

theorem homogeneous_finrank (k : ℕ) :
    Module.finrank K (homogeneousSpace K k) = 4^k := by
  rw [(homogeneousCoefficients (K := K) k).finrank_eq, Module.finrank_finsupp_self,
    Fintype.card_congr (Equiv.vectorEquivFin (Fin 4) k)]
  simp

theorem relationSpace_le_homogeneous (c : Fin 4 → Fin 4 → K) (k : ℕ) :
    relationSpace c k ≤ homogeneousSpace K k := by
  apply Submodule.span_le.mpr
  rintro p ⟨u,v,i,hlen,hp⟩
  have hw (a b : Fin 4) : letterWord K (u++[a,b]++v) ∈ homogeneousSpace K k := by
    apply Submodule.subset_span
    refine ⟨u++[a,b]++v, ?_, rfl⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  rcases hp with rfl | rfl
  · exact hw i i
  · exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.sub_mem _ (hw i j) (hw j i))

theorem eval_squareRelation (P : Fin 4 → A) (hP : ∀ i, P i*P i=P i)
    (u v : List (Fin 4)) (i : Fin 4) :
    formalEval (K := K) P (squareRelation K u v i) = wordValue P (u++[i]++v) := by
  simp only [squareRelation, formalEval_letter, wordValue_append]
  simp [wordValue, hP]

theorem eval_commutatorRelation (P : Fin 4 → A) (c : Fin 4 → Fin 4 → K)
    (hc : ∀ i, Commute (P i) (∑ j, c i j • P j))
    (u v : List (Fin 4)) (i : Fin 4) :
    formalEval P (commutatorRelation c u v i) = 0 := by
  have h : P i * (∑ j, c i j • P j) - (∑ j, c i j • P j) * P i = 0 :=
    sub_eq_zero.mpr (hc i).eq
  have he : formalEval P (commutatorRelation c u v i) =
      wordValue P u * (P i * (∑ j, c i j • P j) -
        (∑ j, c i j • P j) * P i) * wordValue P v := by
    simp only [commutatorRelation, map_sum, map_smul, map_sub, formalEval_letter,
      wordValue_append]
    simp only [wordValue, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc, mul_sub, sub_mul, Finset.sum_sub_distrib, smul_sub, mul_assoc]
  rw [he, h, mul_zero, zero_mul]

/-- The degree-k relations vanish after evaluating projections and passing
modulo words of strictly smaller degree. -/
theorem relations_evaluate_to_lower_words (P : Fin 4 → A)
    (hP : ∀ i, P i*P i=P i) (c : Fin 4 → Fin 4 → K)
    (hc : ∀ i, Commute (P i) (∑ j, c i j • P j)) (k : ℕ) :
    relationSpace c (k+1) ≤ (wordSpace P k).comap (formalEval (K := K) P) := by
  apply Submodule.span_le.mpr
  rintro p ⟨u,v,i,hlen,hp⟩
  change formalEval P p ∈ wordSpace (K := K) P k
  rcases hp with rfl | rfl
  · rw [eval_squareRelation P hP]
    apply Submodule.subset_span
    refine ⟨u++[i]++v, ?_, rfl⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · rw [eval_commutatorRelation P c hc]
    exact Submodule.zero_mem _

theorem homogeneous_eval_mem (P : Fin 4 → A) (k : ℕ)
    (p : homogeneousSpace K k) : formalEval P p.val ∈ wordSpace (K := K) P k := by
  have hle : homogeneousSpace K k ≤ (wordSpace P k).comap (formalEval (K := K) P) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    change formalEval P (letterWord K w) ∈ wordSpace P k
    rw [formalEval_letter]
    exact Submodule.subset_span ⟨w,hw.le,rfl⟩
  exact hle p.property

theorem gradedEval_range (P : Fin 4 → A) (k : ℕ) :
    LinearMap.range (gradedEval (K := K) P k) = newDirections (K := K) P k := by
  apply le_antisymm
  · rintro _ ⟨p,rfl⟩
    exact Submodule.mem_map.mpr ⟨formalEval P p.val, homogeneous_eval_mem P (k+1) p, rfl⟩
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    change (wordSpace (K := K) P k).mkQ (wordValue P w) ∈
      LinearMap.range (gradedEval P k)
    by_cases he : w.length=k+1
    · have hm : letterWord K w ∈ homogeneousSpace K (k+1) :=
        Submodule.subset_span ⟨w,he,rfl⟩
      refine ⟨⟨letterWord K w,hm⟩, ?_⟩
      simp [gradedEval]
    · have hm : wordValue P w ∈ wordSpace (K := K) P k :=
        Submodule.subset_span ⟨w,by omega,rfl⟩
      have hz : (wordSpace (K := K) P k).mkQ (wordValue P w) = 0 := by
        exact (Submodule.Quotient.mk_eq_zero _).mpr hm
      rw [hz]
      exact Submodule.zero_mem _

theorem degreeRelations_le_ker (P : Fin 4 → A) (hP : ∀ i, P i*P i=P i)
    (c : Fin 4 → Fin 4 → K) (hc : ∀ i, Commute (P i) (∑ j, c i j • P j)) (k : ℕ) :
    degreeRelations c (k+1) ≤ LinearMap.ker (gradedEval (K := K) P k) := by
  intro p hp
  change (wordSpace (K := K) P k).mkQ (formalEval P p.val) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (relations_evaluate_to_lower_words P hP c hc k hp)

set_option backward.isDefEq.respectTransparency false in
/-- The graded dimension inequality from the actual projection identities.
No surjectivity or relation-vanishing premise is assumed. -/
theorem associated_graded_dimension_le (P : Fin 4 → A)
    (hP : ∀ i, P i*P i=P i) (c : Fin 4 → Fin 4 → K)
    (hc : ∀ i, Commute (P i) (∑ j, c i j • P j)) (k : ℕ) :
    Module.finrank K (newDirections (K := K) P k) ≤
      Module.finrank K (DegreeQuotient c (k+1)) := by
  have hr := LinearMap.finrank_range_add_finrank_ker (K := K)
    (V := homogeneousSpace K (k+1)) (V₂ := A ⧸ wordSpace (K := K) P k) (gradedEval P k)
  have hq := Submodule.finrank_quotient_add_finrank (R := K) (M := homogeneousSpace K (k+1)) (degreeRelations c (k+1))
  have hk := Submodule.finrank_mono (degreeRelations_le_ker P hP c hc k)
  rw [gradedEval_range] at hr
  change Module.finrank K (homogeneousSpace K (k+1) ⧸ degreeRelations c (k+1)) +
    Module.finrank K (degreeRelations c (k+1)) = _ at hq
  change Module.finrank K (newDirections (K := K) P k) ≤
    Module.finrank K (homogeneousSpace K (k+1) ⧸ degreeRelations c (k+1))
  omega

end SynchronousBinary.FourGraded
