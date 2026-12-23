import SynchronousBinary.Six.Analysis.SixSchurNormal

/-! Inverses in a support corner, built by adding the complementary identity
before inverting. Both inverse laws and the dimension-independent inverse-norm
bound are part of the output. The zero corner requires no separate case. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open scoped ComplexOrder Ring
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def cornerInverse (p x : A) := (x+(1-p))⁻¹ʳ*p
structure CornerInverse (p x g : A) (d : ℝ) : Prop where
  supported : p*g=g ∧ g*p=g
  inverse : x*g=p ∧ g*x=p
  positive : 0≤g
  bound : ‖g‖≤d⁻¹

theorem cornerInverse_spec (p x : A) (hp : IsStarProjection p) (sx : IsSelfAdjoint x)
    (px : p*x=x) {d : ℝ} (hd : 0<d) (d1 : d≤1) (lo : d • p≤x) : CornerInverse p x (cornerInverse p x) d := by
  let L := x+(1-p)
  have xp : x*p=x := by simpa only [star_mul,hp.isSelfAdjoint.star_eq,sx.star_eq] using congrArg star px
  have lp : L*p=x := by rw [add_mul,xp,hp.one_sub_mul_self,add_zero]
  have pl : p*L=x := by rw [mul_add,px,hp.mul_one_sub_self,add_zero]
  have comm : Commute p L := pl.trans lp.symm
  have low : algebraMap ℝ A d ≤ L := by
    rw [Algebra.algebraMap_eq_smul_one]
    calc _ = d • p+d • (1-p) := by rw [← smul_add,add_sub_cancel]
         _ ≤ x+1*(1-p) := add_le_add lo (by simpa only [one_smul,one_mul] using smul_le_smul_of_nonneg_right d1 hp.one_sub.nonneg)
         _ = _ := by rw [one_mul]
  let u := Units.map (algebraMap ℝ A).toMonoidHom (Units.mk0 d hd.ne')
  have u0 : 0 ≤ (u:A) := by change 0≤algebraMap ℝ A d; rw [Algebra.algebraMap_eq_smul_one]; exact smul_nonneg hd.le zero_le_one
  have hu : IsUnit L := CStarAlgebra.isUnit_of_le (u:A) low (u.isUnit.isStrictlyPositive u0)
  let G := L⁻¹ʳ
  have com : Commute p G := commute_inv_of_commute hu comm
  have G0 : 0≤G := by
    have H := CFC.inv_nonneg_of_nonneg hu.unit (by rw [IsUnit.unit_spec]; exact u0.trans low)
    simpa only [←Ring.inverse_unit,IsUnit.unit_spec] using H
  have Gtop : G ≤ algebraMap ℝ A d⁻¹ := by
    have rel : (u:A) ≤ (hu.unit:A) := by rw [IsUnit.unit_spec]; exact low
    have h := CStarAlgebra.inv_le_inv u0 rel
    change (↑hu.unit⁻¹ : A) ≤ algebraMap ℝ A d⁻¹ at h
    simpa only [←Ring.inverse_unit,IsUnit.unit_spec] using h
  have nG : ‖G‖ ≤ d⁻¹ := (CStarAlgebra.norm_le_iff_le_algebraMap G (inv_nonneg.mpr hd.le) G0).mpr Gtop
  change CornerInverse p x (G*p) d
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,com.symm.mul_nonneg G0 hp.nonneg,?_⟩
  · rw [←mul_assoc,com.eq,mul_assoc,hp.isIdempotentElem.eq]
  · rw [mul_assoc,hp.isIdempotentElem.eq]
  · rw [←pl, mul_assoc p L,←mul_assoc L G,Ring.mul_inverse_cancel L hu,one_mul,hp.isIdempotentElem.eq]
  · rw [mul_assoc,px,←lp,←mul_assoc,Ring.inverse_mul_cancel L hu,one_mul]
  · exact (norm_mul_le ..).trans (by simpa only [mul_one] using mul_le_mul nG (IsStarProjection.norm_le _ hp) (norm_nonneg _) (inv_nonneg.mpr hd.le))

omit [PartialOrder A] [StarOrderedRing A] in
lemma cornerInverse_unique {p x g g' : A} (gp : g*p=g) (pg : p*g'=g') (left : g*x=p) (right : x*g'=p) : g=g' := by
  calc g = g*(x*g') := by rw [right,gp]
       _ = _ := by rw [←mul_assoc,left,pg]

/-- These inverses are exactly the restrictions which appear in the five-row
trace formulas; the sign is reversed on the negative side. -/
theorem sides_inverses {x : A} (S : Sides x) (sx : IsSelfAdjoint x) (hu : IsUnit x) {d : ℝ}
    (d0 : 0<d) (d1 : d≤1) (pe : d • S.E≤x⁺) (ne : d • S.F≤x⁻) :
    cornerInverse S.E x⁺=x⁻¹ʳ*S.E ∧ cornerInverse S.F x⁻= -(x⁻¹ʳ*S.F) := by
  have ei := cornerInverse_spec S.E x⁺ S.eproj (CFC.posPart_nonneg _).isSelfAdjoint S.ePos d0 d1 pe
  have fi := cornerInverse_spec S.F x⁻ S.fproj (CFC.negPart_nonneg _).isSelfAdjoint S.fNeg d0 d1 ne
  have e := (commute_inv_of_commute hu (S.eComm sx)).eq
  have f := (commute_inv_of_commute hu (S.fComm sx)).eq
  constructor
  · refine cornerInverse_unique ei.supported.2 ?_ ei.inverse.2 ?_
    · rw [←mul_assoc,e,mul_assoc,S.eproj.isIdempotentElem.eq]
    · rw [←S.eH,mul_assoc S.E,←mul_assoc x,Ring.mul_inverse_cancel _ hu,one_mul,S.eproj.isIdempotentElem.eq]
  · refine cornerInverse_unique fi.supported.2 ?_ fi.inverse.2 ?_
    · rw [mul_neg,←mul_assoc,f,mul_assoc,S.fproj.isIdempotentElem.eq]
    · rw [mul_neg,show x⁻= -(S.F*x) by rw [S.fH,neg_neg],neg_mul,neg_neg,mul_assoc S.F,←mul_assoc x,Ring.mul_inverse_cancel _ hu,one_mul,S.fproj.isIdempotentElem.eq]

end SynchronousBinary.Six.Front
