import SynchronousBinary.Six.Geometry.SixFrontExpansion

/-! Resolvents transported by a completed matching. One horizontal root is missing;
its value is exactly one, hence it contributes its mass to the inverse trace and
is annihilated by the edge square root. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open VonNeumannOrder ProjectionDifference
open scoped ComplexOrder CStarAlgebra Ring
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma sqrt_fixed_left (p a : A) (hp : IsStarProjection p) (ha : IsSelfAdjoint a) (pa : p*a=a) : p*CFC.sqrt a=CFC.sqrt a := by
  have ap : a*p=a := by simpa only [star_mul,hp.isSelfAdjoint.star_eq,ha.star_eq] using congrArg star pa
  have z : a*(1-p)=0 := by rw [mul_sub,mul_one,ap,sub_self]
  have hz := sqrt_mul_zero _ _ z
  have hh := congrArg star hz
  rw [star_mul,hp.one_sub.isSelfAdjoint.star_eq,(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,star_zero,
    sub_mul,one_mul,sub_eq_zero] at hh
  exact hh.symm

lemma edge_square_nonneg {E X : A} (he : IsStarProjection E) (ex : E*X=X) (xp : 0≤X) (xu : X≤E) : 0 ≤ E-X^2 := by
  have n := (CStarAlgebra.norm_le_one_iff_of_nonneg X xp).mpr (xu.trans he.le_one)
  have sq : X^2 ≤ (1:A) := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ xp.isSelfAdjoint.sq_nonneg).mp
    exact (norm_pow_le' X (by decide : 0<2)).trans (pow_le_one₀ (norm_nonneg _) n)
  have h := star_left_conjugate_le_conjugate sq E
  have xe : X*E=X := by simpa only [star_mul,he.isSelfAdjoint.star_eq,xp.isSelfAdjoint.star_eq] using congrArg star ex
  rw [he.isSelfAdjoint.star_eq,mul_one,he.isIdempotentElem.eq, pow_two,←mul_assoc E X X,ex,mul_assoc,xe] at h
  simpa only [pow_two,sub_nonneg] using h

omit [StarOrderedRing A] in
/-- Inverse calculus in a rectangle rather than the full unital algebra. -/
lemma rect_inverse_transport {E F X Y V : A} (rv : Rect F E V) (inter : V*X=Y*V) {d : ℝ} {i j : A}
    (ix : CornerInverse E X i d) (iy : CornerInverse F Y j d) : j*V=V*i := by
  calc _ = j*V*E := by rw [mul_assoc,rv.right]
       _ = j*(V*X)*i := by simp only [mul_assoc,ix.inverse.1,rv.right]
       _ = _ := by rw [inter,←mul_assoc j Y,iy.inverse.2,rv.left]

lemma corner_commute_sqrt {E X : A} {z : A}
    (cz : Commute z E) (cx : Commute z X) : Commute z (CFC.sqrt (E-X^2)) :=
  ((cz.sub_right (cx.pow_right 2)).symm.cfcₙ_nnreal NNReal.sqrt).symm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {M : VonNeumannAlgebra V} {E F X Y : M.toStarSubalgebra}

namespace Matching
variable (m : Matching M E F X Y)
lemma rect (e : IsStarProjection E) : Rect F E m.v.val := by
  have er := (m.hp.le_iff_mul_eq_left e).mp m.le
  have ie : m.v.initial*E=m.v.initial := by rw [m.initial,sub_mul,e.isIdempotentElem.eq,er]
  refine ⟨by simpa only [m.final] using m.v.final_mul,?_⟩
  calc _ = m.v.val*(m.v.initial*E) := by rw [←mul_assoc,m.v.mul_initial]
       _ = _ := by rw [ie,m.v.mul_initial]

lemma inverse_trace (τ : M.toStarSubalgebra →ₗ[ℝ] ℝ) (tr : ∀ a b,τ (a*b)=τ (b*a))
    (e : IsStarProjection E) {d : ℝ} {i j : M.toStarSubalgebra} (ix : CornerInverse E X i d) (iy : CornerInverse F Y j d) :
    τ i=τ j+τ m.root := by
  have er := (m.hp.le_iff_mul_eq_right e).mp m.le
  have root : i*m.root=m.root := by
    calc _ = i*(X*m.root) := by rw [m.at_one]
         _ = _ := by rw [←mul_assoc,ix.inverse.2,er]
  have h := rect_inverse_transport (m.rect e) m.intertwine ix iy
  have t := tr (star m.v.val) (m.v.val*i)
  rw [←mul_assoc,show star m.v.val*m.v.val=E-m.root from m.initial,sub_mul,ix.supported.1,
    ←h,mul_assoc,show m.v.val*star m.v.val=F from m.final,iy.supported.2,map_sub,tr m.root i,root] at t
  linarith

/-- Traced test blocks may use either resolvent, including the shifted one. -/
lemma edge_resolvent (e : IsStarProjection E) (ex : Rect E E X) (xp : 0≤X) (xu : X≤E)
    (c : ℝ) {d : ℝ} {i j : M.toStarSubalgebra} (ix : CornerInverse E (X+c • E) i d) (iy : CornerInverse F (Y+c • F) j d) :
    let W := m.v.val*CFC.sqrt (E-X^2)
    gram₀ j W=(E-X^2)*i := by
  let R := CFC.sqrt (E-X^2)
  have pr := m.rect e
  have inter : m.v.val*(X+c • E)=(Y+c • F)*m.v.val := by rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,pr.left,pr.right,m.intertwine]
  have move := rect_inverse_transport pr inter ix iy
  have cE : Commute i E := ix.supported.2.trans ix.supported.1.symm
  have cX : Commute i X := by
    have c : i*(X+c • E)=(X+c • E)*i := ix.inverse.2.trans ix.inverse.1.symm
    simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,ix.supported.1,ix.supported.2] at c; exact add_right_cancel c
  have cr : Commute i R := corner_commute_sqrt cE cX
  have zero : (E-X^2)*m.root=0 := by rw [sub_mul,(m.hp.le_iff_mul_eq_right e).mp m.le,sq,mul_assoc,m.at_one,m.at_one,sub_self]
  have zR : R*m.root=0 := sqrt_mul_zero _ _ zero
  have re : R*E=R := by
    have py : E*(E-X^2)=E-X^2 := by rw [mul_sub,e.isIdempotentElem.eq,sq,←mul_assoc,ex.left]
    change CFC.sqrt (E-X^2)*E = CFC.sqrt (E-X^2)
    simpa only [star_mul,e.isSelfAdjoint.star_eq,(CFC.sqrt_nonneg (E-X^2)).isSelfAdjoint.star_eq] using congrArg star (sqrt_fixed_left E _ e (e.isSelfAdjoint.sub (xp.isSelfAdjoint.pow _)) py)
  have rr : R*R=E-X^2 := CFC.sqrt_mul_sqrt_self _ (edge_square_nonneg e ex.left xp xu)
  change star (m.v.val*R)*j*(m.v.val*R)=(E-X^2)*i
  calc _ = R*(star m.v.val*(j*m.v.val))*R := by have sr : star R=R := (CFC.sqrt_nonneg (E-X^2)).isSelfAdjoint.star_eq; simp only [star_mul,sr,mul_assoc]
       _ = R*(E-m.root)*i*R := by rw [move,←mul_assoc (star m.v.val),show star m.v.val*m.v.val=E-m.root from m.initial]; simp only [mul_assoc]
       _ = _ := by rw [mul_sub,re,zR,sub_zero,mul_assoc,cr.eq,←mul_assoc,rr]
end Matching

end SynchronousBinary.Six.Front
