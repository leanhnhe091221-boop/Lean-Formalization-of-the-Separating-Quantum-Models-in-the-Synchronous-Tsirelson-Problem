import SynchronousBinary.Six.Geometry.SixPairCompletion

/-! Stitch the two completed polar matchings into the horizontal clock shift.
The unpaired directions are filled by a trace-preserving equivalence inside the
factor. The extension is kept in the statement, so later edge calculations know
which part of the shift the off-diagonal blocks use. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Six.Front
open VonNeumannOrder VonNeumannFactor
open scoped ComplexOrder CStarAlgebra Ring
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

structure Matching (M : VonNeumannAlgebra V) (E F X Y : M.toStarSubalgebra) where
  v : PartialIsometry M
  root : M.toStarSubalgebra
  hp : IsStarProjection root
  le : root ≤ E
  at_one : X*root=root
  initial : v.initial=E-root
  final : v.final=F
  intertwine : v.val*X=Y*v.val

variable {M : VonNeumannAlgebra V}
private lemma final_fix (v : PartialIsometry M) (F : M.toStarSubalgebra) (h : v.final=F) : F*v.val=v.val := h ▸ v.final_mul
lemma shift_matchings_with_bridge {E F X Y D : M.toStarSubalgebra} (he : IsStarProjection E) (_hf : IsStarProjection F)
    (sx : IsSelfAdjoint X) (sy : IsSelfAdjoint Y) (sd : IsSelfAdjoint D) (ex : E*X=X)
    (p : Matching M E F D Y) (q : Matching M E F X Y) (u : M.toStarSubalgebra) (ui : star u*u=q.root) (uf : u*star u=p.root) (ut : u*(star u*u)=u) :
    ∃ T : PartialIsometry M, T.initial=E ∧ T.final=E ∧ D*T.val=T.val*X ∧ star T.val*D*T.val=X ∧
      T.val*(E-q.root)=star p.v.val*q.v.val ∧ star T.val*(E-p.root)=star q.v.val*p.v.val := by
  let g := star p.v.val*q.v.val
  have gi : star g*g = E-q.root := by
    calc _ = star q.v.val*(p.v.val*star p.v.val)*q.v.val := by simp [g,mul_assoc]
         _ = star q.v.val*F*q.v.val := congrArg (fun a => star q.v.val*a*q.v.val) p.final
         _ = _ := by rw [mul_assoc,final_fix q.v F q.final]; exact q.initial
  have gf : g*star g = E-p.root := by
    calc _ = star p.v.val*(q.v.val*star q.v.val)*p.v.val := by simp [g,mul_assoc]
         _ = star p.v.val*F*p.v.val := congrArg (fun a => star p.v.val*a*p.v.val) q.final
         _ = _ := by rw [mul_assoc,final_fix p.v F p.final]; exact p.initial
  let G : PartialIsometry M := ⟨g,by rw [gi,←q.initial]; change star p.v.val*q.v.val*q.v.initial=_; rw [mul_assoc,q.v.mul_initial]⟩

  let U : PartialIsometry M := ⟨u,ut⟩
  have qi : E*q.root=q.root := (q.hp.le_iff_mul_eq_right he).mp q.le
  have pi' : E*p.root=p.root := (p.hp.le_iff_mul_eq_right he).mp p.le
  have hi : G.initial*U.initial=0 := by change (star g*g)*(star u*u)=0; rw [gi,ui,sub_mul,qi,q.hp.isIdempotentElem.eq,sub_self]
  have hfin : G.final*U.final=0 := by change (g*star g)*(u*star u)=0; rw [gf,uf,sub_mul,pi',p.hp.isIdempotentElem.eq,sub_self]
  obtain ⟨T,vt,ti,tf,ext⟩ := G.orthogonal_add U hi hfin
  have ti' : T.initial=E := by rw [ti]; change star g*g+star u*u=E; rw [gi,ui,sub_add_cancel]
  have tf' : T.final=E := by rw [tf]; change g*star g+u*star u=E; rw [gf,uf,sub_add_cancel]
  have dp : D*star p.v.val=star p.v.val*Y := by simpa only [star_mul,sd.star_eq,sy.star_eq] using congrArg star p.intertwine
  have gr : D*g=g*X := by dsimp [g]; rw [←mul_assoc,dp,mul_assoc,←q.intertwine,mul_assoc]
  have rx : q.root*X=q.root := by simpa only [star_mul,sx.star_eq,q.hp.isSelfAdjoint.star_eq] using congrArg star q.at_one
  have exti : u*q.root=u := ui ▸ U.mul_initial
  have extf : p.root*u=u := uf ▸ U.final_mul
  have ur : D*u=u*X := calc _ = D*(p.root*u) := by rw [extf]
                            _ = u := by rw [←mul_assoc,p.at_one,extf]
                            _ = (u*q.root)*X := by rw [mul_assoc,rx,exti]
                            _ = _ := by rw [exti]
  have rel : D*T.val=T.val*X := by rw [vt,mul_add,add_mul,gr,ur]
  have back : star T.val*(E-p.root)=star g := by
    have pre : G.final*T.val=g := by
      rw [vt,mul_add,G.final_mul,←U.final_mul,←mul_assoc,hfin,zero_mul,add_zero]
    simpa only [star_mul,show G.final=E-p.root from gf,G.final_projection.isSelfAdjoint.star_eq,
      star_sub,he.isSelfAdjoint.star_eq,p.hp.isSelfAdjoint.star_eq] using congrArg star pre
  refine ⟨T,ti',tf',rel,?_,gi ▸ ext.2,?_⟩
  · rw [mul_assoc,rel,←mul_assoc,show star T.val*T.val=E from ti',ex]
  · simpa only [g,star_mul,star_star] using back

lemma shift_matchings (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (fac : IsFactor M)
    (tr : ∀ a b,τ (a*b)=τ (b*a)) (faith : ∀ a,τ (star a*a)=0 → a=0)
    {E F X Y D : M.toStarSubalgebra} (he : IsStarProjection E) (_hf : IsStarProjection F)
    (sx : IsSelfAdjoint X) (sy : IsSelfAdjoint Y) (sd : IsSelfAdjoint D) (ex : E*X=X)
    (p : Matching M E F D Y) (q : Matching M E F X Y) (eq : τ p.root=τ q.root) :
    ∃ T : PartialIsometry M, T.initial=E ∧ T.final=E ∧ D*T.val=T.val*X ∧ star T.val*D*T.val=X ∧
      T.val*(E-q.root)=star p.v.val*q.v.val ∧ star T.val*(E-p.root)=star q.v.val*p.v.val := by
  obtain ⟨u,ui,uf,ut⟩ := equal_trace_projection_equivalence M fac τ tr faith p.root q.root p.hp q.hp eq
  exact shift_matchings_with_bridge he _hf sx sy sd ex p q u ui uf ut

end SynchronousBinary.Six.Front
