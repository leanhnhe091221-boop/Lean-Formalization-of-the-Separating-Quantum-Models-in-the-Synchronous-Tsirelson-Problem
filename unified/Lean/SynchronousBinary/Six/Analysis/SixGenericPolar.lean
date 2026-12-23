import SynchronousBinary.Six.Analysis.SixEndpointMass

/-! The actual off-diagonal block and its polar isometry for a tilted pair.
Its initial and final spaces are computed from the entire closed-range support.
The corner inverse identities follow from the same companion subtraction. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open VonNeumannOrder OperatorSupport ProjectionDifference
open scoped ComplexOrder CStarAlgebra Ring
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The generic partial isometry before extension across the character faces. -/
theorem generic_polar (M : VonNeumannAlgebra V) (H C S : M.toStarSubalgebra) (D : Sides H)
    (sh : IsSelfAdjoint H) (sc : IsSelfAdjoint C) (hu : IsUnit H) (δ : ℝ)
    (sup : S=support M (C-δ • H⁻¹ʳ)) (anti : (C-δ • H⁻¹ʳ)*H= -(H*(C-δ • H⁻¹ʳ))) :
    let W := D.F*C*D.E
    Commute D.E S ∧ Commute D.F S ∧ D.E*C*D.E=δ • (H⁻¹ʳ*D.E) ∧ D.F*C*D.F=δ • (H⁻¹ʳ*D.F) ∧
    ∃ g : PartialIsometry M, g.initial=D.E*S ∧ g.final=D.F*S ∧ g.val*CFC.abs W=W ∧ g.val*H⁺=H⁻*g.val ∧ support M (CFC.abs W)=D.E*S := by
  let Z := C-δ • H⁻¹ʳ
  have sz : IsSelfAdjoint Z := sc.sub ((IsSelfAdjoint.all δ).smul sh.ringInverse)
  have swaps := anti_swaps_sides sh hu D anti
  change Z*D.E=D.F*Z ∧ Z*D.F=D.E*Z at swaps
  have sw (p q : M.toStarSubalgebra) (sp : IsStarProjection p) (e₁ : Z*p=q*Z) (e₂ : Z*q=p*Z) : Commute p S := by
    have h : Commute p (star Z*Z) := by
      change p*(star Z*Z)=star Z*Z*p
      rw [sz.star_eq,←mul_assoc,←e₂,mul_assoc,←e₁,mul_assoc]
    have s := support_commute M p (star Z*Z) sp.isSelfAdjoint h
    rw [support_star_mul,sz.star_eq] at s; exact sup.symm ▸ s
  have eS := sw D.E D.F D.eproj swaps.1 swaps.2
  have fS := sw D.F D.E D.fproj swaps.2 swaps.1
  have IE := commute_inv_of_commute hu (D.eComm sh)
  have IF := commute_inv_of_commute hu (D.fComm sh)
  have dec : C=Z+δ • H⁻¹ʳ := (sub_add_cancel _ _).symm
  have block (p q : M.toStarSubalgebra) (sp : IsStarProjection p) (pq : p*q=0) (sw : Z*p=q*Z) (c : Commute p H⁻¹ʳ) : p*C*p=δ • (H⁻¹ʳ*p) := by
    calc _ = p*(Z*p)+δ • (p*H⁻¹ʳ*p) := by rw [dec]; simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_assoc]
         _ = _ := by rw [sw,←mul_assoc,pq,zero_mul,zero_add,c.eq,mul_assoc,sp.isIdempotentElem.eq]
  let W := D.F*C*D.E
  have w : W = Z*D.E := by
    calc _ = D.F*(Z*D.E)+δ • (D.F*H⁻¹ʳ*D.E) := by dsimp [W]; rw [dec]; simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_assoc]
         _ = _ := by rw [swaps.1,←mul_assoc,D.fproj.isIdempotentElem.eq,IF.eq,mul_assoc,D.orth',mul_zero,smul_zero,add_zero]
  have wstar : star W=D.E*Z := by rw [w,star_mul,D.eproj.isSelfAdjoint.star_eq,sz.star_eq]
  have si : support M (star W)=D.E*S := by rw [wstar,sup,support_sandwich_left M D.E Z D.eproj (sup ▸ eS)]
  have sf : support M W=D.F*S := by rw [w,swaps.1,sup,support_sandwich_left M D.F Z D.fproj (sup ▸ fS)]
  have inter : W*H⁺=H⁻*W := by
    have rel := (parts_intertwine H Z sh anti (commute_abs_of_anti sh anti)).1
    calc _ = Z*H⁺ := by rw [w,mul_assoc,D.ePos]
         _ = _ := by rw [rel,w,swaps.1,←mul_assoc,show H⁻*D.F=H⁻ by simpa only [star_mul,D.fproj.isSelfAdjoint.star_eq,(CFC.negPart_nonneg H).isSelfAdjoint.star_eq] using congrArg star D.fNeg]
  obtain ⟨g,ga,gi,gf,gfix,gr,_⟩ := polar_intertwining M W H⁺ H⁻ (CFC.posPart_nonneg _).isSelfAdjoint (CFC.negPart_nonneg _).isSelfAdjoint inter
  refine ⟨eS,fS,block D.E D.F D.eproj D.orth swaps.1 IE,block D.F D.E D.fproj D.orth' swaps.2 IF,⟨g,gi ▸ gfix⟩,gi.trans si,gf.trans sf,ga,gr,?_⟩
  rw [support_abs]; exact si



end SynchronousBinary.Six.Front
