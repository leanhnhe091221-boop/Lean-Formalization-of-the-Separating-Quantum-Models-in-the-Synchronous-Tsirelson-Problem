import SynchronousBinary.Four.Approximation.FourGraded
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.RingTheory.Congruence.Basic

/-! The genuine noncommutative algebra behind the degree-wise relation spaces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.FourGraded
variable {K : Type*} [CommRing K]

abbrev WordAlgebra (K : Type*) [CommRing K] := MonoidAlgebra K (FreeMonoid (Fin 4))

def coefficients : WordAlgebra K ≃ₗ[K] FormalWords K :=
  MonoidAlgebra.coeffLinearEquiv K

def wordPolynomial (w : List (Fin 4)) : WordAlgebra K :=
  MonoidAlgebra.single (FreeMonoid.ofList w) 1

@[simp] theorem coefficients_wordPolynomial (w : List (Fin 4)) :
    coefficients (wordPolynomial (K := K) w) = letterWord K w := rfl

@[simp] theorem wordPolynomial_mul (u v : List (Fin 4)) :
    wordPolynomial (K := K) u * wordPolynomial v = wordPolynomial (u++v) := by
  simp only [wordPolynomial, MonoidAlgebra.single_mul_single, one_mul]
  rfl

def appendLeft (u : List (Fin 4)) : FormalWords K →ₗ[K] FormalWords K :=
  Finsupp.lmapDomain K K (fun v => u++v)

def appendRight (v : List (Fin 4)) : FormalWords K →ₗ[K] FormalWords K :=
  Finsupp.lmapDomain K K (fun u => u++v)

@[simp] theorem appendLeft_letter (u v : List (Fin 4)) :
    appendLeft (K := K) u (letterWord K v) = letterWord K (u++v) := by
  simp [appendLeft,letterWord]

@[simp] theorem appendRight_letter (u v : List (Fin 4)) :
    appendRight (K := K) v (letterWord K u) = letterWord K (u++v) := by
  simp [appendRight,letterWord]

def allRelations (c : Fin 4 → Fin 4 → K) : Submodule K (FormalWords K) :=
  ⨆ k, relationSpace c k

theorem appendLeft_relationSpace (c : Fin 4 → Fin 4 → K) (w : List (Fin 4)) (k : ℕ) :
    (relationSpace c k).map (appendLeft w) ≤ relationSpace c (w.length+k) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro p ⟨u,v,i,hlen,hp⟩
  change appendLeft w p ∈ relationSpace c (w.length+k)
  apply Submodule.subset_span
  refine ⟨w++u,v,i,by simp only [List.length_append]; omega, ?_⟩
  rcases hp with rfl | rfl
  · left
    simp [squareRelation,List.append_assoc]
  · right
    simp [commutatorRelation,map_sum,map_smul,map_sub,List.append_assoc]

theorem appendRight_relationSpace (c : Fin 4 → Fin 4 → K) (w : List (Fin 4)) (k : ℕ) :
    (relationSpace c k).map (appendRight w) ≤ relationSpace c (k+w.length) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro p ⟨u,v,i,hlen,hp⟩
  change appendRight w p ∈ relationSpace c (k+w.length)
  apply Submodule.subset_span
  refine ⟨u,v++w,i,by simp only [List.length_append]; omega, ?_⟩
  rcases hp with rfl | rfl
  · left
    simp [squareRelation,List.append_assoc]
  · right
    simp [commutatorRelation,map_sum,map_smul,map_sub,List.append_assoc]

theorem appendLeft_allRelations (c : Fin 4 → Fin 4 → K) (w : List (Fin 4)) :
    (allRelations c).map (appendLeft w) ≤ allRelations c := by
  rw [allRelations,Submodule.map_iSup]
  apply iSup_le
  intro k
  exact (appendLeft_relationSpace c w k).trans (le_iSup (relationSpace c) (w.length+k))

theorem appendRight_allRelations (c : Fin 4 → Fin 4 → K) (w : List (Fin 4)) :
    (allRelations c).map (appendRight w) ≤ allRelations c := by
  rw [allRelations,Submodule.map_iSup]
  apply iSup_le
  intro k
  exact (appendRight_relationSpace c w k).trans (le_iSup (relationSpace c) (k+w.length))

theorem coefficients_word_mul (w : List (Fin 4)) (p : WordAlgebra K) :
    coefficients (wordPolynomial w * p) = appendLeft w (coefficients p) := by
  induction p using MonoidAlgebra.induction_on with
  | of m =>
    change coefficients (wordPolynomial w * wordPolynomial (FreeMonoid.toList m)) = _
    rw [wordPolynomial_mul,coefficients_wordPolynomial]
    change letterWord K (w ++ FreeMonoid.toList m) = appendLeft w (letterWord K (FreeMonoid.toList m))
    simp
  | add p q hp hq => simp only [mul_add,map_add,hp,hq]
  | smul r p hp => simp only [mul_smul_comm,map_smul,hp]

theorem coefficients_mul_word (w : List (Fin 4)) (p : WordAlgebra K) :
    coefficients (p * wordPolynomial w) = appendRight w (coefficients p) := by
  induction p using MonoidAlgebra.induction_on with
  | of m =>
    change coefficients (wordPolynomial (FreeMonoid.toList m) * wordPolynomial w) = _
    rw [wordPolynomial_mul,coefficients_wordPolynomial]
    change letterWord K (FreeMonoid.toList m ++ w) = appendRight w (letterWord K (FreeMonoid.toList m))
    simp
  | add p q hp hq => simp only [add_mul,map_add,hp,hq]
  | smul r p hp => simp only [smul_mul_assoc,map_smul,hp]

def algebraRelations (c : Fin 4 → Fin 4 → K) : Submodule K (WordAlgebra K) :=
  (allRelations c).comap coefficients.toLinearMap

theorem algebraRelations_mul_left (c : Fin 4 → Fin 4 → K) (p q : WordAlgebra K)
    (hq : q ∈ algebraRelations c) : p*q ∈ algebraRelations c := by
  induction p using MonoidAlgebra.induction_on with
  | of m =>
    change coefficients (wordPolynomial (FreeMonoid.toList m)*q) ∈ allRelations c
    rw [coefficients_word_mul]
    exact appendLeft_allRelations c (FreeMonoid.toList m)
      (Submodule.mem_map.mpr ⟨coefficients q,hq,rfl⟩)
  | add p r hp hr =>
    rw [add_mul]
    exact Submodule.add_mem _ hp hr
  | smul r p hp =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r hp

theorem algebraRelations_mul_right (c : Fin 4 → Fin 4 → K) (p q : WordAlgebra K)
    (hp : p ∈ algebraRelations c) : p*q ∈ algebraRelations c := by
  induction q using MonoidAlgebra.induction_on with
  | of m =>
    change coefficients (p*wordPolynomial (FreeMonoid.toList m)) ∈ allRelations c
    rw [coefficients_mul_word]
    exact appendRight_allRelations c (FreeMonoid.toList m)
      (Submodule.mem_map.mpr ⟨coefficients p,hp,rfl⟩)
  | add q r hq hr =>
    rw [mul_add]
    exact Submodule.add_mem _ hq hr
  | smul r q hq =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r hq

def quadraticIdeal (c : Fin 4 → Fin 4 → K) : TwoSidedIdeal (WordAlgebra K) :=
  TwoSidedIdeal.mk' (algebraRelations c)
    (Submodule.zero_mem _) (fun hp hq => Submodule.add_mem _ hp hq)
    (fun hp => Submodule.neg_mem _ hp)
    (fun {p q} hq => algebraRelations_mul_left c p q hq)
    (fun {p q} hp => algebraRelations_mul_right c p q hp)

abbrev QuadraticAlgebra (c : Fin 4 → Fin 4 → K) := (quadraticIdeal c).ringCon.Quotient

def quotientMap (c : Fin 4 → Fin 4 → K) : WordAlgebra K →ₐ[K] QuadraticAlgebra c :=
  (quadraticIdeal c).ringCon.mkₐ K

@[simp] theorem quotientMap_eq_zero (c : Fin 4 → Fin 4 → K) (p : WordAlgebra K) :
    quotientMap c p = 0 ↔ coefficients p ∈ allRelations c := by
  change ((p : (quadraticIdeal c).ringCon.Quotient) =
    ((0 : WordAlgebra K) : (quadraticIdeal c).ringCon.Quotient)) ↔ _
  rw [RingCon.eq]
  change p-0 ∈ algebraRelations c ↔ _
  simp [algebraRelations]

end SynchronousBinary.FourGraded
