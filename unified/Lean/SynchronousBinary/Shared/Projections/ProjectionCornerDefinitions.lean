import Mathlib.RingTheory.Idempotents
import Mathlib.Algebra.Star.NonUnitalSubalgebra
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! The actual algebraic corner at a self-adjoint projection, with that projection
as its unit. The ring structure is Mathlib's idempotent corner. -/
noncomputable section
namespace SynchronousBinary.ProjectionCorner
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

def starSubalgebra (L : A) (hL : IsStarProjection L) : NonUnitalStarSubalgebra ℂ A where
  carrier := Subsemigroup.corner L
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨a',rfl⟩ ⟨b',rfl⟩
    exact ⟨a'+b',by simp [mul_add,add_mul]⟩
  mul_mem' := (Subsemigroup.corner L).mul_mem
  smul_mem' := by
    rintro c a ⟨a',rfl⟩
    exact ⟨c • a',by simp only [mul_smul_comm,smul_mul_assoc]⟩
  star_mem' := by
    rintro a ⟨a',rfl⟩
    exact ⟨star a',by simp only [star_mul,hL.isSelfAdjoint.star_eq,mul_assoc]⟩

abbrev Corner (L : A) (hL : IsStarProjection L) := ↥(starSubalgebra L hL)

instance (L : A) (hL : IsStarProjection L) : Ring (Corner L hL) :=
  inferInstanceAs (Ring hL.isIdempotentElem.Corner)
instance (L : A) (hL : IsStarProjection L) : Algebra ℂ (Corner L hL) :=
  Algebra.ofModule
    (fun c a b => Subtype.ext (smul_mul_assoc c (a:A) (b:A)))
    (fun c a b => Subtype.ext (by change (a:A)*(c • (b:A))=c • ((a:A)*(b:A)); rw [mul_smul_comm]))

lemma corner_left (L : A) (hL : IsStarProjection L) (a : Corner L hL) : L*(a:A)=a :=
  ((Subsemigroup.mem_corner_iff hL.isIdempotentElem).mp a.property).1
lemma corner_right (L : A) (hL : IsStarProjection L) (a : Corner L hL) : (a:A)*L=a :=
  ((Subsemigroup.mem_corner_iff hL.isIdempotentElem).mp a.property).2

@[simp] lemma corner_coe_one (L : A) (hL : IsStarProjection L) : ((1 : Corner L hL):A)=L := rfl
@[simp] lemma corner_coe_star (L : A) (hL : IsStarProjection L) (a : Corner L hL) :
    ((star a : Corner L hL):A)=star (a:A) := rfl
@[simp] lemma corner_coe_smul (L : A) (hL : IsStarProjection L) (c : ℂ) (a : Corner L hL) :
    ((c • a : Corner L hL):A)=c • (a:A) := rfl
@[simp] lemma corner_coe_add (L : A) (hL : IsStarProjection L) (a b : Corner L hL) :
    ((a+b : Corner L hL):A)=(a:A)+(b:A) := rfl
@[simp] lemma corner_coe_mul (L : A) (hL : IsStarProjection L) (a b : Corner L hL) :
    ((a*b : Corner L hL):A)=(a:A)*(b:A) := rfl
@[simp] lemma corner_coe_zero (L : A) (hL : IsStarProjection L) : ((0 : Corner L hL):A)=0 := rfl
@[simp] lemma corner_coe_sum {I : Type*} (L : A) (hL : IsStarProjection L)
    (s : Finset I) (f : I → Corner L hL) : ((∑ i ∈ s, f i : Corner L hL):A)=∑ i ∈ s, (f i:A) :=
  map_sum (show Corner L hL →+ A from
    { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ => rfl }) f s

end SynchronousBinary.ProjectionCorner
