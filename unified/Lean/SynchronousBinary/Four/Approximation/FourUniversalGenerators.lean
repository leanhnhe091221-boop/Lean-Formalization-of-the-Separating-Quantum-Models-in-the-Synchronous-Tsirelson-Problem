import SynchronousBinary.Four.Approximation.FourHomogeneousQuotient

/-! Square-zero generators and the central sum in the equal-weight algebra. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.FourGraded
open FourWordSpan
variable {K : Type*} [Field K]

@[simp] theorem coefficients_symm_letter (w : List (Fin 4)) :
    (coefficients (K := K)).symm (letterWord K w) = wordPolynomial w := rfl

@[simp] theorem project_letter_nil (c : Fin 4 → Fin 4 → K) :
    project c (letterWord K []) = 1 := by
  change quotientMap c 1 = 1
  exact map_one _

theorem project_letter_append (c : Fin 4 → Fin 4 → K) (u v : List (Fin 4)) :
    project c (letterWord K (u++v)) = project c (letterWord K u) * project c (letterWord K v) := by
  change quotientMap c (wordPolynomial (u++v)) =
    quotientMap c (wordPolynomial u) * quotientMap c (wordPolynomial v)
  rw [← wordPolynomial_mul,map_mul]

theorem project_appendLeft (c : Fin 4 → Fin 4 → K) (w : List (Fin 4)) (p : FormalWords K) :
    project c (appendLeft w p) = project c (letterWord K w) * project c p := by
  have he : coefficients.symm (appendLeft w p) = wordPolynomial w * coefficients.symm p := by
    apply (coefficients (K := K)).injective
    simp only [LinearEquiv.apply_symm_apply,coefficients_word_mul]
  simp only [project,LinearMap.comp_apply,LinearEquiv.coe_coe,AlgHom.toLinearMap_apply,
    he,coefficients_symm_letter,map_mul]

def generator (c : Fin 4 → Fin 4 → K) (i : Fin 4) : QuadraticAlgebra c :=
  project c (letterWord K [i])

theorem generator_word (c : Fin 4 → Fin 4 → K) (w : List (Fin 4)) :
    wordValue (generator c) w = project c (letterWord K w) := by
  induction w with
  | nil => simp [wordValue]
  | cons i w ih =>
    change generator c i * wordValue (generator c) w = _
    rw [ih]
    exact (project_letter_append c [i] w).symm

theorem generator_square (c : Fin 4 → Fin 4 → K) (i : Fin 4) :
    generator c i * generator c i = 0 := by
  change project c (letterWord K [i]) * project c (letterWord K [i]) = 0
  rw [← project_letter_append, project_eq_zero]
  apply le_iSup (relationSpace c) 2
  exact Submodule.subset_span ⟨[],[],i,rfl,Or.inl rfl⟩

theorem generator_commute_weighted (c : Fin 4 → Fin 4 → K) (i : Fin 4) :
    Commute (generator c i) (∑ j, c i j • generator c j) := by
  have hr : commutatorRelation c [] [] i ∈ allRelations c :=
    le_iSup (relationSpace c) 2 (Submodule.subset_span ⟨[],[],i,rfl,Or.inr rfl⟩)
  have hz := (project_eq_zero c _).mpr hr
  have he : project c (commutatorRelation c [] [] i) =
      generator c i * (∑ j, c i j • generator c j) -
        (∑ j, c i j • generator c j) * generator c i := by
    simp only [commutatorRelation,map_sum,map_smul,map_sub,List.nil_append,List.append_nil]
    simp [generator,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
      ← project_letter_append,smul_sub,Finset.sum_sub_distrib]
  exact sub_eq_zero.mp (he.symm.trans hz)

def equalCoefficients (K : Type*) [Field K] : Fin 4 → Fin 4 → K := fun _ _ => 1

def centralSum : QuadraticAlgebra (equalCoefficients K) :=
  ∑ i, generator (equalCoefficients K) i

theorem centralSum_commute_generator (i : Fin 4) :
    Commute (centralSum (K := K)) (generator (equalCoefficients K) i) := by
  simpa [equalCoefficients,centralSum] using
    (generator_commute_weighted (equalCoefficients K) i).symm

theorem centralSum_commute_word (w : List (Fin 4)) :
    Commute (centralSum (K := K)) (project (equalCoefficients K) (letterWord K w)) := by
  rw [← generator_word]
  induction w with
  | nil => exact Commute.one_right _
  | cons i w ih => exact (centralSum_commute_generator i).mul_right ih

theorem centralSum_commute (a : QuadraticAlgebra (equalCoefficients K)) :
    Commute (centralSum (K := K)) a := by
  obtain ⟨p,rfl⟩ := project_surjective (equalCoefficients K) a
  induction p using Finsupp.induction_linear with
  | zero => simpa only [map_zero] using Commute.zero_right (centralSum (K := K))
  | add p q hp hq => simpa only [map_add] using hp.add_right hq
  | single w r =>
    have he : (Finsupp.single w r : FormalWords K) = r • letterWord K w := by simp [letterWord]
    rw [he,map_smul]
    exact (centralSum_commute_word w).smul_right r

end SynchronousBinary.FourGraded
