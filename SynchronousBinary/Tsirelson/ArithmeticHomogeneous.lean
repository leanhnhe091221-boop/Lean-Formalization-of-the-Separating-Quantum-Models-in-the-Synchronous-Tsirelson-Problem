import SynchronousBinary.Tsirelson.ArithmeticCoordinates
import SynchronousBinary.Tsirelson.GapIndependentRelative

/-! Clearing denominators over the field of ratios of eight gaps. Both
parts of each fraction are homogeneous integral polynomials of equal degree.
A finite family has one common denominator of this form. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open MvPolynomial

abbrev IntGapPolynomial := MvPolynomial (Fin 8) ℤ

def invGaps (z : GapVector) : GapVector := fun i => (z i)⁻¹
def evalZ (ξ : GapVector) : IntGapPolynomial →+* ℝ := eval₂Hom (Int.castRingHom ℝ) ξ

def HomogeneousValue (ξ : GapVector) (x : ℝ) : Prop :=
  ∃ (n : ℕ) (A B : IntGapPolynomial), A.IsHomogeneous n ∧ B.IsHomogeneous n ∧
    evalZ ξ B ≠ 0 ∧ evalZ ξ A = x * evalZ ξ B

namespace HomogeneousValue
variable {ξ : GapVector} {x y : ℝ}

theorem rat (ξ : GapVector) (q : ℚ) : HomogeneousValue ξ q := by
  refine ⟨0,C q.num,C (q.den : ℤ),isHomogeneous_C _ _,isHomogeneous_C _ _,?_,?_⟩
  · simp [evalZ]
  simp only [evalZ,eval₂Hom_C,Int.coe_castRingHom,Int.cast_natCast,Rat.cast_def]
  exact (div_mul_cancel₀ _ (by exact_mod_cast q.den_ne_zero)).symm

theorem add (hx : HomogeneousValue ξ x) (hy : HomogeneousValue ξ y) :
    HomogeneousValue ξ (x+y) := by
  obtain ⟨m,A,B,hA,hB,hb,he⟩ := hx
  obtain ⟨n,P,Q,hP,hQ,hq,hf⟩ := hy
  refine ⟨m+n,A*Q+B*P,B*Q,(hA.mul hQ).add (hB.mul hP),hB.mul hQ,
    by rw [map_mul]; exact mul_ne_zero hb hq,?_⟩
  rw [map_add,map_mul,map_mul,map_mul,he,hf]
  ring

theorem mul (hx : HomogeneousValue ξ x) (hy : HomogeneousValue ξ y) :
    HomogeneousValue ξ (x*y) := by
  obtain ⟨m,A,B,hA,hB,hb,he⟩ := hx
  obtain ⟨n,P,Q,hP,hQ,hq,hf⟩ := hy
  refine ⟨m+n,A*P,B*Q,hA.mul hP,hB.mul hQ,
    by rw [map_mul]; exact mul_ne_zero hb hq,?_⟩
  rw [map_mul,map_mul,he,hf]
  ring

theorem inv (hx : HomogeneousValue ξ x) : HomogeneousValue ξ x⁻¹ := by
  by_cases h : x = 0
  · simpa [h] using rat ξ 0
  obtain ⟨m,A,B,hA,hB,hb,he⟩ := hx
  exact ⟨m,B,A,hB,hA,by rw [he]; exact mul_ne_zero h hb,by rw [he,inv_mul_cancel_left₀ h]⟩

theorem of_mem {z : GapVector} (hz : z 7 ≠ 0) (hx : x ∈ relativeField z) :
    HomogeneousValue (invGaps z) x := by
  refine IntermediateField.adjoin_induction ℚ
    (p := fun x _ => HomogeneousValue (invGaps z) x) ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩
    refine ⟨1,X i,X 7,isHomogeneous_X _ _,isHomogeneous_X _ _,?_,?_⟩
    · simp [evalZ,invGaps,hz]
    simp [evalZ,invGaps,div_eq_mul_inv]
    rw [mul_right_comm,mul_inv_cancel₀ hz,one_mul]
  · exact rat _
  · exact fun _ _ _ _ ha hb => ha.add hb
  · exact fun _ _ h => h.inv
  · exact fun _ _ _ _ ha hb => ha.mul hb

theorem simultaneous {J : Type*} (s : Finset J) (x : J → ℝ)
    (h : ∀ i, HomogeneousValue ξ (x i)) :
    ∃ (n : ℕ) (B : IntGapPolynomial) (A : J → IntGapPolynomial),
      B.IsHomogeneous n ∧ evalZ ξ B ≠ 0 ∧
      ∀ i ∈ s, (A i).IsHomogeneous n ∧ evalZ ξ (A i) = x i * evalZ ξ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0,1,fun _ => 0,isHomogeneous_one _ _,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨m,B,A,hB,hb,he⟩ := ih
    obtain ⟨n,P,Q,hP,hQ,hq,hf⟩ := h i
    refine ⟨m+n,B*Q,fun j => if j = i then B*P else A j * Q,hB.mul hQ,
      by rw [map_mul]; exact mul_ne_zero hb hq,?_⟩
    intro j hj
    dsimp only
    split
    · next hji =>
        subst j
        exact ⟨hB.mul hP,by rw [map_mul,map_mul,hf]; ring⟩
    next hji =>
      obtain ⟨hA,hA'⟩ := he j ((Finset.mem_insert.mp hj).resolve_left hji)
      exact ⟨hA.mul hQ,by rw [map_mul,map_mul,hA',mul_assoc]⟩

end HomogeneousValue

end SynchronousBinary.Tsirelson.Word
