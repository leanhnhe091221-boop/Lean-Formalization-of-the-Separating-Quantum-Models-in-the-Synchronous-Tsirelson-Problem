import SynchronousBinary.Six.Geometry.SixPairCharacters
import SynchronousBinary.Shared.Traces.DiffuseProjectionTraceRange

/-! Generic versus character support of the tilted pair. Polar intertwining
makes the odd trace vanish on the generic support even for non-closed range. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open VonNeumannOrder OperatorSupport ProjectionDifference
open scoped ComplexOrder CStarAlgebra Ring
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
lemma proj_prod {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q) (h : Commute p q) : IsStarProjection (p*q) :=
  ⟨by change p*q*(p*q)=_; rw [mul_assoc p q,←mul_assoc q p,h.symm.eq,mul_assoc p q,hq.isIdempotentElem.eq,←mul_assoc,hp.isIdempotentElem.eq],
   by change star (p*q)=_; rw [star_mul,hp.isSelfAdjoint.star_eq,hq.isSelfAdjoint.star_eq,h.symm.eq]⟩

omit [PartialOrder A] [StarOrderedRing A] in
lemma inv_anti {h z : A} (hu : IsUnit h) (hz : z*h= -(h*z)) : z*h⁻¹ʳ= -(h⁻¹ʳ*z) := by
  have e := congrArg (fun t : A => h⁻¹ʳ*t*h⁻¹ʳ) hz
  change h⁻¹ʳ*(z*h)*h⁻¹ʳ = h⁻¹ʳ*(-(h*z))*h⁻¹ʳ at e
  rw [mul_assoc _ (z*h),mul_assoc z,Ring.mul_inverse_cancel _ hu,mul_one, mul_neg,neg_mul,←mul_assoc h⁻¹ʳ h,Ring.inverse_mul_cancel _ hu,one_mul] at e
  exact eq_neg_of_add_eq_zero_left (by rw [← neg_eq_iff_add_eq_zero]; exact e.symm)

omit [PartialOrder A] [StarOrderedRing A] in
lemma commute_inv_of_commute {h y : A} (hu : IsUnit h) (c : Commute y h) : Commute y h⁻¹ʳ := by
  obtain ⟨u,rfl⟩ := hu; rw [Ring.inverse_unit]; exact c.units_inv_right

lemma parts_on_eigen {h e : A} (sh : IsSelfAdjoint h) (he : IsStarProjection e)
    (c : ℝ) (ev : h*e=c • e) :
    h⁺*e=c⁺ • e ∧ h⁻*e=c⁻ • e := by
  have eh : e*h=c • e := by simpa only [star_mul,sh.star_eq,he.isSelfAdjoint.star_eq,star_smul,star_trivial] using congrArg star ev
  have ch : Commute e h := eh.trans ev.symm
  let R := CFC.abs h
  have cr : Commute e R := by change Commute e (CFC.sqrt (star h*h)); rw [sh.star_eq]; exact ((ch.mul_right ch).symm.cfcₙ_nnreal NNReal.sqrt).symm
  have rr : R*R=h*h := by simpa only [sh.star_eq] using CFC.abs_mul_abs h
  have r0 : 0 ≤ R*e := cr.symm.mul_nonneg (CFC.abs_nonneg _) he.nonneg
  have h2 : (R*e)*(R*e) = (|c| • e)*(|c| • e) := by
    rw [mul_assoc,←mul_assoc e R,cr.eq,mul_assoc R e,he.isIdempotentElem.eq,←mul_assoc,rr,mul_assoc,ev,mul_smul_comm,ev,
      smul_mul_assoc,mul_smul_comm,he.isIdempotentElem.eq,smul_smul,smul_smul,← sq c,← sq |c|,sq_abs]
  have re : R*e=|c| • e := by simpa only [CFC.sqrt_mul_self _ r0,CFC.sqrt_mul_self _ (smul_nonneg (abs_nonneg c) he.nonneg)] using congrArg CFC.sqrt h2
  have p := congrArg (· * e) (CFC.posPart_add_negPart h sh)
  have n := congrArg (· * e) (CFC.posPart_sub_negPart h sh)
  change (h⁺+h⁻)*e=R*e at p; change (h⁺-h⁻)*e=h*e at n
  rw [add_mul,re] at p; rw [sub_mul,ev] at n
  have P : h⁺*e=((|c|+c)/2) • e := by calc _ = (1/2:ℝ) • ((h⁺*e+h⁻*e)+(h⁺*e-h⁻*e)) := by module
                                           _ = _ := by rw [p,n]; module
  have N : h⁻*e=((|c|-c)/2) • e := by calc _ = (1/2:ℝ) • ((h⁺*e+h⁻*e)-(h⁺*e-h⁻*e)) := by module
                                           _ = _ := by rw [p,n]; module
  by_cases hc : 0 ≤ c
  · simp only [abs_of_nonneg hc] at P N
    simpa only [posPart_eq_self.mpr hc,negPart_eq_zero.mpr hc,sub_self,zero_div,show (c+c)/2=c by ring] using And.intro P N
  · have hc' := le_of_not_ge hc
    simp only [abs_of_nonpos hc'] at P N
    simpa only [posPart_eq_zero.mpr hc',negPart_eq_neg.mpr hc',neg_add_cancel,zero_div,show (-c-c)/2= -c by ring] using And.intro P N

lemma Sides.on_positive_eigen {h e : A} (D : Sides h) (sh : IsSelfAdjoint h) (he : IsStarProjection e)
    (c : ℝ) (hc : 0<c) (ev : h*e=c • e) : D.E*e=e ∧ D.F*e=0 := by
  have h := (parts_on_eigen sh he c ev).1
  rw [posPart_eq_self.mpr hc.le,←D.eH,mul_assoc,ev,mul_smul_comm] at h
  have ee : D.E*e=e := by simpa only [smul_smul,inv_mul_cancel₀ hc.ne',one_smul] using congrArg (c⁻¹ • ·) h
  exact ⟨ee,by have eq := congrArg (· * e) D.sum; rw [add_mul,ee,one_mul] at eq; exact add_eq_left.mp eq⟩

lemma Sides.on_negative_eigen {h e : A} (D : Sides h) (sh : IsSelfAdjoint h) (he : IsStarProjection e)
    (c : ℝ) (hc : 0<c) (ev : h*e=(-c) • e) : D.F*e=e ∧ D.E*e=0 := by
  have heq := (parts_on_eigen sh he (-c) ev).2
  rw [negPart_eq_neg.mpr (neg_nonpos.mpr hc.le),neg_neg,show h⁻= -(D.F*h) by rw [D.fH,neg_neg]] at heq
  have eq := congrArg (fun a => c⁻¹ • a) heq
  simp only [neg_mul,mul_assoc,ev,neg_smul,mul_neg,neg_neg,mul_smul_comm,smul_smul,inv_mul_cancel₀ hc.ne',one_smul] at eq
  refine ⟨eq,?_⟩; have t := congrArg (· * e) D.sum
  rw [add_mul,eq,one_mul] at t; exact add_eq_right.mp t

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

lemma support_sandwich_left (M : VonNeumannAlgebra V) (p z : M.toStarSubalgebra) (hp : IsStarProjection p)
    (hc : Commute p (support M z)) : support M (p*z) = p*support M z := by
  let R := support M (p*z); let S := support M z
  have pr : IsStarProjection R := support_isProjection M _
  have ps : IsStarProjection S := support_isProjection M _
  have pS : IsStarProjection (p*S) := proj_prod hp ps hc
  have small : (p*S)*(p*z)=p*z := by rw [mul_assoc,← mul_assoc S p,hc.symm.eq,mul_assoc p S,support_mul,←mul_assoc,hp.isIdempotentElem.eq]
  have e : (p*S)*R=R := by
    apply Subtype.ext; exact leftSupport_minimal_mul _ _ (pS.map M.toStarSubalgebra.subtype) (congrArg Subtype.val small)
  have hz : (R*p-p)*z=0 := by rw [sub_mul,mul_assoc,support_mul,sub_self]
  have ht : (R*p-p)*S=0 := by apply Subtype.ext; exact mul_support_zero _ _ (congrArg Subtype.val hz)
  rw [sub_mul,mul_assoc,sub_eq_zero] at ht
  exact le_antisymm ((pr.le_iff_mul_eq_right pS).mpr e) ((pS.le_iff_mul_eq_right pr).mpr ht)

/-- An odd trace vanishes on the entire support on which the anticommuting
operator pairs opposite spectral spaces. -/
lemma trace_anti_support (M : VonNeumannAlgebra V) (τ : M.toStarSubalgebra →ₗ[ℝ] ℝ)
    (tr : ∀ x y,τ (x*y)=τ (y*x)) (h z : M.toStarSubalgebra) (sh : IsSelfAdjoint h) (sz : IsSelfAdjoint z)
    (hz : z*h= -(h*z)) : τ (h*support M z)=0 := by
  obtain ⟨U,_,hi,_,_,_,hv⟩ := polar_intertwining M z h (-h) sh sh.neg (by rw [neg_mul,hz])
  rw [sz.star_eq] at hi
  have odd := congrArg τ hv
  change τ (U*h*star U)=τ ((-h)*support M z) at odd
  rw [tr (U*h),←mul_assoc,hi,tr,neg_mul,map_neg] at odd
  linarith

end SynchronousBinary.Six.Front
