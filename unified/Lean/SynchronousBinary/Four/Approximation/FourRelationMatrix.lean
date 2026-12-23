import SynchronousBinary.Four.Approximation.FourFiltration
import SynchronousBinary.Four.Approximation.FourSpecialization
import SynchronousBinary.Four.Approximation.FourGraded
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The finite relation matrix in each homogeneous degree. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.FourGraded
variable {K : Type*} [Field K]

theorem relationColumn_mem (c : Fin 4 → Fin 4 → K) (d : ℕ) (t : RelationIndex d) :
    relationColumn c d t ∈ relationSpace c (d+2) := by
  apply Submodule.subset_span
  refine ⟨t.2.1.val,t.2.2.1.val,t.2.2.2.1, ?_, ?_⟩
  · have h₁ := t.2.1.property
    have h₂ := t.2.2.1.property
    have h₃ := t.1.isLt
    omega
  · unfold relationColumn
    split <;> simp

theorem relationSpace_eq_span_columns (c : Fin 4 → Fin 4 → K) (d : ℕ) :
    relationSpace c (d+2) = Submodule.span K (Set.range (relationColumn c d)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro p ⟨u,v,i,hlen,hp⟩
    let l : Fin (d+1) := ⟨u.length,by omega⟩
    let left : List.Vector (Fin 4) l.val := ⟨u,rfl⟩
    let right : List.Vector (Fin 4) (d-l.val) := ⟨v,by dsimp [l]; omega⟩
    rcases hp with rfl | rfl
    · apply Submodule.subset_span
      exact ⟨⟨l,left,right,i,true⟩,rfl⟩
    · apply Submodule.subset_span
      exact ⟨⟨l,left,right,i,false⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact relationColumn_mem c d t

def homogeneousCoordinates (k : ℕ) :
    homogeneousSpace K k ≃ₗ[K] (List.Vector (Fin 4) k → K) :=
  (homogeneousCoefficients (K := K) k).trans
    (Finsupp.linearEquivFunOnFinite K K (List.Vector (Fin 4) k))

@[simp] theorem homogeneousCoordinates_apply (k : ℕ) (p : homogeneousSpace K k)
    (w : List.Vector (Fin 4) k) : homogeneousCoordinates k p w = p.val w.val := by
  rfl

def homogeneousColumn (c : Fin 4 → Fin 4 → K) (d : ℕ) (t : RelationIndex d) :
    homogeneousSpace K (d+2) :=
  ⟨relationColumn c d t, relationSpace_le_homogeneous c (d+2) (relationColumn_mem c d t)⟩

theorem degreeRelations_eq_span_columns (c : Fin 4 → Fin 4 → K) (d : ℕ) :
    degreeRelations c (d+2) = Submodule.span K (Set.range (homogeneousColumn c d)) := by
  apply Submodule.map_injective_of_injective (homogeneousSpace K (d+2)).injective_subtype
  rw [degreeRelations, Submodule.map_comap_eq, Submodule.range_subtype,
    inf_eq_right.mpr (relationSpace_le_homogeneous c (d+2)), Submodule.map_span,
    ← Set.range_comp]
  change relationSpace c (d+2) = Submodule.span K (Set.range (relationColumn c d))
  exact relationSpace_eq_span_columns c d

theorem coordinates_degreeRelations (c : Fin 4 → Fin 4 → K) (d : ℕ) :
    (degreeRelations c (d+2)).map (homogeneousCoordinates (K := K) (d+2)).toLinearMap =
      Submodule.span K (Set.range (relationMatrix c d).col) := by
  rw [degreeRelations_eq_span_columns, Submodule.map_span, ← Set.range_comp]
  congr 1

theorem relationMatrix_rank (c : Fin 4 → Fin 4 → K) (d : ℕ) :
    (relationMatrix c d).rank = Module.finrank K (degreeRelations c (d+2)) := by
  rw [Matrix.rank_eq_finrank_span_cols, ← coordinates_degreeRelations]
  exact (homogeneousCoordinates (K := K) (d+2)).finrank_map_eq _

/-- The relation matrix is the full homogeneous relation space, so its rank
subtracts from the actual number of free words. -/
theorem degreeQuotient_finrank (c : Fin 4 → Fin 4 → K) (d : ℕ) :
    Module.finrank K (DegreeQuotient c (d+2)) = 4^(d+2) - (relationMatrix c d).rank := by
  have h := Submodule.finrank_quotient_add_finrank (R := K)
    (M := homogeneousSpace K (d+2)) (degreeRelations c (d+2))
  rw [homogeneous_finrank, ← relationMatrix_rank] at h
  change Module.finrank K (DegreeQuotient c (d+2)) + (relationMatrix c d).rank = 4^(d+2) at h
  omega

/-- Coefficient specialization commutes with forming the complete relation matrix. -/
theorem relationMatrix_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (c : Fin 4 → Fin 4 → R) (d : ℕ) :
    (relationMatrix c d).map f = relationMatrix (fun i j => f (c i j)) d := by
  classical
  ext w t
  by_cases ht : t.2.2.2.2 = true
  · simp [relationMatrix,relationColumn,ht,squareRelation,letterWord,Finsupp.single_apply]
  · simp [relationMatrix,relationColumn,ht,commutatorRelation,letterWord,
      Finsupp.single_apply,smul_eq_mul]

/-- Specializing the polynomial relation coefficients at rational values can
only increase the dimension relative to an algebraically independent point.
This applies to the actual degree-wise quadratic relation quotients. -/
theorem degreeQuotient_specialization_ge_two {L σ : Type*} [Field L] [Algebra ℚ L]
    (c : Fin 4 → Fin 4 → MvPolynomial σ ℚ) (a : σ → L)
    (ha : AlgebraicIndependent ℚ a) (v : σ → ℚ) (d : ℕ) :
    Module.finrank L (DegreeQuotient (fun i j => MvPolynomial.aeval a (c i j)) (d+2)) ≤
      Module.finrank ℚ (DegreeQuotient (fun i j => MvPolynomial.eval v (c i j)) (d+2)) := by
  classical
  rw [degreeQuotient_finrank,degreeQuotient_finrank]
  have h := FourSpecialization.rational_rank_le_generic (relationMatrix c d) a ha v
  have he : (relationMatrix c d).map (MvPolynomial.aeval a) =
      relationMatrix (fun i j => MvPolynomial.aeval a (c i j)) d :=
    relationMatrix_map (MvPolynomial.aeval a).toRingHom c d
  rw [relationMatrix_map (MvPolynomial.eval v),he] at h
  exact Nat.sub_le_sub_left h _

theorem degreeQuotient_low_degree (c : Fin 4 → Fin 4 → K) (k : ℕ) (hk : k<2) :
    Module.finrank K (DegreeQuotient c k) = 4^k := by
  have hR : relationSpace c k = ⊥ := by
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro p ⟨u,v,i,hlen,_⟩
    omega
  have hD : degreeRelations c k = ⊥ := by simp [degreeRelations,hR]
  have h := Submodule.finrank_quotient_add_finrank (R := K)
    (M := homogeneousSpace K k) (degreeRelations c k)
  have hz : Module.finrank K (degreeRelations c k) = 0 := by rw [hD,finrank_bot]
  rw [hz,add_zero,homogeneous_finrank] at h
  exact h

theorem degreeQuotient_specialization {L σ : Type*} [Field L] [Algebra ℚ L]
    (c : Fin 4 → Fin 4 → MvPolynomial σ ℚ) (a : σ → L)
    (ha : AlgebraicIndependent ℚ a) (v : σ → ℚ) (k : ℕ) :
    Module.finrank L (DegreeQuotient (fun i j => MvPolynomial.aeval a (c i j)) k) ≤
      Module.finrank ℚ (DegreeQuotient (fun i j => MvPolynomial.eval v (c i j)) k) := by
  by_cases hk : k<2
  · rw [degreeQuotient_low_degree _ k hk,degreeQuotient_low_degree _ k hk]
  · have he : k=(k-2)+2 := by omega
    rw [he]
    exact degreeQuotient_specialization_ge_two c a ha v (k-2)

/-- The connected algebraic reduction for a stationary generic tuple. -/
theorem stationary_filtration_specialization {L A σ : Type*}
    [Field L] [Ring A] [Algebra L A] [Algebra ℚ L]
    (P : Fin 4 → A) (hP : ∀ i, P i*P i=P i)
    (c : Fin 4 → Fin 4 → MvPolynomial σ ℚ) (a : σ → L)
    (ha : AlgebraicIndependent ℚ a)
    (hc : ∀ i, Commute (P i) (∑ j, MvPolynomial.aeval a (c i j) • P j))
    (v : σ → ℚ) (n : ℕ) :
    Module.finrank L (SynchronousBinary.FourWordSpan.wordSpace (K := L) P n) ≤
      1 + ∑ j ∈ Finset.range n,
        Module.finrank ℚ (SynchronousBinary.FourGraded.DegreeQuotient
          (fun i j => MvPolynomial.eval v (c i j)) (j+1)) := by
  apply (filtered_dimension_le P hP (fun i j => MvPolynomial.aeval a (c i j)) hc n).trans
  apply Nat.add_le_add_left
  exact Finset.sum_le_sum fun j _ => degreeQuotient_specialization c a ha v (j+1)

end SynchronousBinary.FourGraded
