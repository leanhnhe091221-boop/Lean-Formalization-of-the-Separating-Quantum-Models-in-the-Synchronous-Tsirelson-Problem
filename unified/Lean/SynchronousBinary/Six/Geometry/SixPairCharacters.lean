import SynchronousBinary.Six.Analysis.SixSignSides

/-! Splitting the kernel of the off-diagonal companion into the four characters
`±1, ±δ`. Two applications of a quadratic polynomial identity suffice; no
approximation of discontinuous characteristic functions by an extra hypothesis. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
open scoped ComplexOrder CStarAlgebra Ring

omit [PartialOrder A] [StarOrderedRing A] in
private theorem split_quad (P T : A) (hp : IsStarProjection P) (ht : IsSelfAdjoint T) (pt : P*T=T) (tp : T*P=T)
    (a b : ℝ) (h : a≠b) (poly : T*T=(a+b) • T-(a*b) • P) :
    ∃ e f : A, IsStarProjection e ∧ IsStarProjection f ∧ P*e=e ∧ P*f=f ∧
      T*e=a • e ∧ T*f=b • f ∧ e+f=P := by
  let S := T-b • P
  have ps : P*S=S := by rw [mul_sub,mul_smul_comm,pt,hp.isIdempotentElem.eq]
  have sp : S*P=S := by rw [sub_mul,smul_mul_assoc,tp,hp.isIdempotentElem.eq]
  have ts : T*S=a • S := by rw [mul_sub,mul_smul_comm,poly,tp]; dsimp [S]; module
  have ss : S*S=(a-b) • S := by change (T-b • P)*S=_; rw [sub_mul,smul_mul_assoc,ts,ps,sub_smul]
  let e := (a-b)⁻¹ • S
  have pe : P*e=e := by rw [mul_smul_comm,ps]
  have ep : e*P=e := by rw [smul_mul_assoc,sp]
  have ee : e*e=e := by
    change ((a-b)⁻¹ • S)*((a-b)⁻¹ • S)=_
    rw [smul_mul_assoc,mul_smul_comm,ss,smul_smul (a-b)⁻¹ (a-b),inv_mul_cancel₀ (sub_ne_zero.mpr h),one_smul]
  have he : IsStarProjection e := ⟨ee,(IsSelfAdjoint.all _).smul (ht.sub ((IsSelfAdjoint.all b).smul hp.isSelfAdjoint))⟩
  have te : T*e=a • e := by change T*((a-b)⁻¹ • S)=a • ((a-b)⁻¹ • S); rw [mul_smul_comm,ts]; module
  have fix : (a-b) • e=S := by change (a-b) • ((a-b)⁻¹ • S)=S; rw [smul_smul,mul_inv_cancel₀ (sub_ne_zero.mpr h),one_smul]
  refine ⟨e,P-e,he, he.sub_of_mul_eq_left hp ep,pe,by rw [mul_sub,hp.isIdempotentElem.eq,pe],te,?_,by abel⟩
  rw [mul_sub,tp,te]
  calc T-a • e = b • (P-e)+(T-b • P-(a-b) • e) := by module
       _ = _ := by rw [fix,show T-b • P=S from rfl,sub_self,add_zero]

omit [PartialOrder A] [StarOrderedRing A] in
/-- The residual corner has four spectral pieces, allowing zero pieces. -/
theorem four_characters (H C J : A) (sh : IsSelfAdjoint H) (hu : IsUnit H) (hj : IsStarProjection J)
    (comm : Commute H J) (δ : ℝ) (hδ : 0<δ) (h1 : δ<1) (squares : H^2+C^2=(1+δ^2) • (1:A))
    (core : C*J=δ • (H⁻¹ʳ*J)) :
    ∃ e₁ f₁ eδ fδ : A, IsStarProjection e₁ ∧ IsStarProjection f₁ ∧ IsStarProjection eδ ∧ IsStarProjection fδ ∧
      H*e₁=e₁ ∧ H*f₁= -f₁ ∧ H*eδ=δ • eδ ∧ H*fδ= -δ • fδ ∧ e₁+f₁+eδ+fδ=J := by
  let T := H^2*J
  have jh := comm.symm.eq
  have j2 := comm.pow_left 2
  have st : IsSelfAdjoint T := by change star (H^2*J)=_; rw [star_mul, (sh.pow 2).star_eq, hj.isSelfAdjoint.star_eq,j2.symm.eq]
  have tj : T*J=T := by rw [mul_assoc,hj.isIdempotentElem.eq]
  have jt : J*T=T := by change J*(H^2*J)=_; rw [←mul_assoc,j2.symm.eq,mul_assoc,hj.isIdempotentElem.eq]
  have ch : C*(H*J)=δ • J := by rw [comm.eq,←mul_assoc,core,smul_mul_assoc,mul_assoc,jh,←mul_assoc,Ring.inverse_mul_cancel _ hu,one_mul]
  have tH : T=(H*J)*H := by change H^2*J=_; rw [sq,mul_assoc,comm.eq,←mul_assoc,comm.eq]
  have ct : C*T=δ • (H*J) := by rw [tH,←mul_assoc,ch,smul_mul_assoc,jh]
  have c2 : C^2*T=δ^2 • J := by rw [sq,mul_assoc,ct,mul_smul_comm,ch,smul_smul,sq]
  have h2 : H^2*T=T*T := by change _= H^2*J*T; rw [mul_assoc,jt]
  have poly := congrArg (· * T) squares
  change (H^2+C^2)*T=((1+δ^2) • (1:A))*T at poly
  rw [add_mul,c2,h2,smul_mul_assoc,one_mul] at poly
  have ne : (1:ℝ) ≠ δ^2 := by nlinarith [mul_pos (sub_pos.mpr h1) (by linarith : 0<1+δ)]
  obtain ⟨J1,Jd,p1,pd,j1,jd,v1,vd,total⟩ := split_quad J T hj st jt tj 1 (δ^2) ne (by rw [one_mul]; exact eq_sub_of_add_eq poly)
  have cj1 : Commute H J1 := by
    have id₁ : (1-δ^2) • J1 = T-δ^2 • J := by
      have tJ := congrArg (T*·) total; change T*(J1+Jd)=T*J at tJ
      rw [mul_add,v1,vd,tj,one_smul] at tJ; rw [← total,← tJ]; module
    have he : J1=(1-δ^2)⁻¹ • (T-δ^2 • J) := by rw [←id₁,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr ne),one_smul]
    rw [he]; exact (((Commute.self_pow H 2).mul_right comm).sub_right (comm.smul_right _)).smul_right _
  have cjd : Commute H Jd := by rw [show Jd=J-J1 by rw [←total]; abel]; exact comm.sub_right cj1
  have half (P : A) (pp : IsStarProjection P) (jP : J*P=P) (hc : Commute H P) (a : ℝ) (ha : 0<a) (ev : T*P=a^2 • P) :
      ∃ e f : A, IsStarProjection e ∧ IsStarProjection f ∧ H*e=a • e ∧ H*f= -a • f ∧ e+f=P := by
    let X := H*P
    have xp : X*P=X := by rw [mul_assoc,pp.isIdempotentElem.eq]
    have px : P*X=X := by rw [←mul_assoc,hc.symm.eq,mul_assoc,pp.isIdempotentElem.eq]
    have poly' : X*X=(a + -a) • X-(a*(-a)) • P := by
      calc _ = H*(H*P) := by dsimp only [X]; rw [mul_assoc,←mul_assoc P H,hc.symm.eq,mul_assoc H P,pp.isIdempotentElem.eq]
           _ = T*P := by change _=H^2*J*P; rw [mul_assoc,jP,sq,mul_assoc]
           _ = _ := by rw [ev]; module
    obtain ⟨e,f,he,hf,pe,pf,ee,ff,ef⟩ := split_quad P X pp (by change star (H*P)=_; rw [star_mul,sh.star_eq,pp.isSelfAdjoint.star_eq,hc.symm.eq]) px xp a (-a) (by linarith) poly'
    exact ⟨e,f,he,hf,by simpa only [X,mul_assoc,pe] using ee,by simpa only [X,mul_assoc,pf] using ff,ef⟩
  obtain ⟨e,f,he,hf,ee,ff,ef⟩ := half J1 p1 j1 cj1 1 one_pos (by simpa using v1)
  obtain ⟨u,v,hU,hV,uu,vv,uv⟩ := half Jd pd jd cjd δ hδ vd
  exact ⟨e,f,u,v,he,hf,hU,hV,by simpa using ee,by simpa using ff,uu,vv,by rw [ef,add_assoc,uv,total]⟩

end SynchronousBinary.Six.Front
