import SynchronousBinary.Six.Analysis.SixCornerInverses

/-! The Sylvester correction for H=Y−rB on the vertical/horizontal decomposition.
Everything is computed in the full algebra, including the inverses on the
vertical corner. No scalar-eigenbasis assumption on Y is used. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open scoped ComplexOrder CStarAlgebra
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

structure Rect (p q a : A) : Prop where
  left : p*a=a
  right : a*q=a

namespace Rect
omit [PartialOrder A] [StarOrderedRing A]
variable {p q e f a b : A}
lemma add (ha : Rect p q a) (hb : Rect p q b) : Rect p q (a+b) := ⟨by rw [mul_add,ha.left,hb.left],by rw [add_mul,ha.right,hb.right]⟩
lemma smul (ha : Rect p q a) (t : ℝ) : Rect p q (t • a) := ⟨by rw [mul_smul_comm,ha.left],by rw [smul_mul_assoc,ha.right]⟩
lemma mul (ha : Rect p q a) (hb : Rect e f b) : Rect p f (a*b) := ⟨by rw [←mul_assoc,ha.left],by rw [mul_assoc,hb.right]⟩
lemma star' (ha : Rect p q a) (sp : IsSelfAdjoint p) (sq : IsSelfAdjoint q) : Rect q p (star a) :=
  ⟨by simpa only [star_mul,sq.star_eq] using congrArg star ha.right,by simpa only [star_mul,sp.star_eq] using congrArg star ha.left⟩
lemma zero_of_mismatch (ha : Rect p q a) (hb : Rect e f b) (h : q*e=0) : a*b=0 := by
  calc _ = a*(q*e)*b := by rw [←mul_assoc,ha.right,mul_assoc,hb.left]
       _ = _ := by rw [h,mul_zero,zero_mul]
lemma extend_right (ha : Rect p q a) (h : q*e=q) : Rect p e a := ⟨ha.left,by
  calc _ = a*(q*e) := by rw [←mul_assoc,ha.right]
       _ = _ := by rw [h,ha.right]⟩
end Rect

structure Split (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] where
  E : A
  F : A
  B : A
  eP : IsStarProjection E
  fP : IsStarProjection F
  bP : IsStarProjection B
  sum : E+F=1
  sub : B≤E

namespace Split
variable (S : Split A)
def P := S.E-S.B
lemma ef : S.E*S.F=0 := by rw [show S.F=1-S.E by rw [←S.sum]; abel]; exact S.eP.mul_one_sub_self
lemma fe : S.F*S.E=0 := by simpa only [star_mul,S.eP.isSelfAdjoint.star_eq,S.fP.isSelfAdjoint.star_eq,star_zero] using congrArg star S.ef
lemma eb : S.E*S.B=S.B := (S.bP.le_iff_mul_eq_right S.eP).mp S.sub
lemma be : S.B*S.E=S.B := (S.bP.le_iff_mul_eq_left S.eP).mp S.sub
lemma pP : IsStarProjection S.P := S.bP.sub_of_mul_eq_right S.eP S.eb
lemma ep : S.E*S.P=S.P := by rw [P,mul_sub,S.eP.isIdempotentElem.eq,S.eb]
lemma pe : S.P*S.E=S.P := by rw [P,sub_mul,S.eP.isIdempotentElem.eq,S.be]
lemma bp : S.B*S.P=0 := by rw [P,mul_sub,S.be,S.bP.isIdempotentElem.eq,sub_self]
lemma pb : S.P*S.B=0 := by rw [P,sub_mul,S.eb,S.bP.isIdempotentElem.eq,sub_self]
lemma fb : S.F*S.B=0 := by nth_rw 1 [← S.eb]; rw [←mul_assoc,S.fe,zero_mul]
lemma bf : S.B*S.F=0 := by nth_rw 1 [← S.be]; rw [mul_assoc,S.ef,mul_zero]
lemma parts : S.P+S.B=S.E := sub_add_cancel ..

def graph (g k Z : A) := g*Z*S.P+k*Z*S.B

/-- The inverse Sylvester map on the rectangular block, with separate denominators
for the zero-digit and one-digit subspaces. -/
lemma graph_equation {Y g k Z : A} (z : Rect S.F S.E Z) (r : ℝ)
    (gy : Rect S.F S.F g) (ky : Rect S.F S.F k) (h₀ : Y*g=S.F) (h₁ : (Y+r • S.F)*k=S.F) :
    let L := S.graph g k Z
    Rect S.F S.E L ∧ L*S.P=g*Z*S.P ∧ L*S.B=k*Z*S.B ∧ Y*L+r • (L*S.B)=Z := by
  let L := S.graph g k Z
  have gp : Rect S.F S.P (g*Z*S.P) := (gy.mul z).mul (Rect.mk S.ep S.pP.isIdempotentElem.eq)
  have kb : Rect S.F S.B (k*Z*S.B) := (ky.mul z).mul (Rect.mk S.eb S.bP.isIdempotentElem.eq)
  have lp : L*S.P=g*Z*S.P := by dsimp only [L,graph]; rw [add_mul,gp.right,mul_assoc _ S.B,S.bp,mul_zero,add_zero]
  have lb : L*S.B=k*Z*S.B := by dsimp only [L,graph]; rw [add_mul,kb.right,mul_assoc _ S.P,S.pb,mul_zero,zero_add]
  refine ⟨(gp.extend_right S.pe).add (kb.extend_right S.be),lp,lb,?_⟩
  change Y*L+r • (L*S.B)=Z
  rw [lb]; unfold L graph; rw [mul_add]
  calc _ = (Y*g)*Z*S.P + ((Y+r • S.F)*k)*Z*S.B := by
            simp only [add_mul,smul_mul_assoc,mul_assoc,ky.left]; module
       _ = _ := by rw [h₀,h₁,z.left,←mul_add,S.parts,z.right]

private lemma sylvester_aux {Y Z L : A} (hy : Rect S.F S.F Y) (_z : Rect S.F S.E Z) (l : Rect S.F S.E L)
    (sy : IsSelfAdjoint Y) (r : ℝ) (eq : Y*L+r • (L*S.B)=Z) :
    bracket (L-star L) (Y-r • S.B)= -(Z+star Z) := by
  have ly : L*Y=0 := l.zero_of_mismatch hy S.ef
  have bl : S.B*L=0 := (Rect.mk S.eb S.bP.isIdempotentElem.eq).zero_of_mismatch l S.bf
  have es := congrArg star eq
  simp only [star_add,star_mul,star_smul,star_trivial,sy.star_eq,S.bP.isSelfAdjoint.star_eq] at es
  have yl : Y*star L=0 := by simpa only [star_mul,sy.star_eq,star_zero] using congrArg star ly
  have lb : star L*S.B=0 := by simpa only [star_mul,S.bP.isSelfAdjoint.star_eq,star_zero] using congrArg star bl
  unfold bracket
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,ly,bl,yl,lb,smul_zero]
  rw [←es,←eq]; simp only [sub_zero,zero_sub]; abel

/-- Both the generator and the linear coupling are odd for the two-colour grading. -/
lemma graph_generator {Y g k Z : A} (hy : Rect S.F S.F Y) (sy : IsSelfAdjoint Y) (z : Rect S.F S.E Z) (r : ℝ)
    (gy : Rect S.F S.F g) (ky : Rect S.F S.F k) (h₀ : Y*g=S.F) (h₁ : (Y+r • S.F)*k=S.F) :
    let L := S.graph g k Z; let K := L-star L; let O := Z+star Z
    star K= -K ∧ IsSelfAdjoint O ∧ S.E*K=K*S.F ∧ S.E*O=O*S.F ∧ bracket K (Y-r • S.B)= -O := by
  obtain ⟨l,_,_,eq⟩ := S.graph_equation z r gy ky h₀ h₁
  let L := S.graph g k Z
  have rel (w : A) (h : Rect S.F S.E w) : S.E*w=0 ∧ w*S.F=0 ∧ S.E*star w=star w ∧ star w*S.F=star w := by
    have st := h.star' S.fP.isSelfAdjoint S.eP.isSelfAdjoint
    exact ⟨(Rect.mk S.eP.isIdempotentElem.eq S.eP.isIdempotentElem.eq).zero_of_mismatch h S.ef,
      h.zero_of_mismatch (Rect.mk S.fP.isIdempotentElem.eq S.fP.isIdempotentElem.eq) S.ef,st.left,st.right⟩
  obtain ⟨e₁,f₁,e₂,f₂⟩ := rel _ l; obtain ⟨e₃,f₃,e₄,f₄⟩ := rel _ z
  dsimp only
  exact ⟨by simp only [star_sub,star_star,neg_sub], by simp only [IsSelfAdjoint,star_add,star_star,add_comm],
    by rw [mul_sub,sub_mul,e₁,f₁,e₂,f₂],by rw [mul_add,add_mul,e₃,f₃,e₄,f₄],S.sylvester_aux hy z l sy r eq⟩

/-- Diagonal quadratic terms in the Schur normal form. -/
lemma graph_quadratic {g k Z : A} (z : Rect S.F S.E Z) (gy : Rect S.F S.F g) (ky : Rect S.F S.F k) (sg : IsSelfAdjoint g) :
    let L := S.graph g k Z; let K := L-star L; let O := Z+star Z
    S.F*quadTerm K O*S.F=(1/2:ℝ) • (L*star Z+Z*star L) ∧
    S.P*quadTerm K O*S.P= -(S.P*star Z*g*Z*S.P) := by
  let L := S.graph g k Z
  have l : Rect S.F S.E L := ((gy.mul z).mul (Rect.mk S.ep S.pe)).add ((ky.mul z).mul (Rect.mk S.eb S.be))
  have lsp := l.star' S.fP.isSelfAdjoint S.eP.isSelfAdjoint
  have zsp := z.star' S.fP.isSelfAdjoint S.eP.isSelfAdjoint
  have llz := l.zero_of_mismatch z S.ef; have zzl := z.zero_of_mismatch l S.ef
  have lsz := lsp.zero_of_mismatch zsp S.fe; have zsl := zsp.zero_of_mismatch lsp S.fe
  have qeq : quadTerm (L-star L) (Z+star Z) = (1/2:ℝ) • ((L*star Z+Z*star L)-(star L*Z+star Z*L)) := by
    simp only [quadTerm,bracket,sub_mul,add_mul,mul_add,mul_sub,llz,zzl,lsz,zsl]; module
  have ff := (l.mul zsp).add (z.mul lsp); have ee := (lsp.mul z).add (zsp.mul l)
  have vanish (a : A) (ha : Rect S.E S.E a) : S.F*a=0 := (Rect.mk S.fP.isIdempotentElem.eq S.fP.isIdempotentElem.eq).zero_of_mismatch ha S.fe
  have vanish' (a : A) (ha : Rect S.F S.F a) : S.P*a=0 := (Rect.mk S.ep S.pe).zero_of_mismatch ha S.ef
  have lp : L*S.P=g*Z*S.P := by dsimp only [L,graph]; rw [add_mul,mul_assoc _ S.P,S.pP.isIdempotentElem.eq,mul_assoc _ S.B,S.bp,mul_zero,add_zero]
  have pl := congrArg star lp
  simp only [star_mul,S.pP.isSelfAdjoint.star_eq,sg.star_eq] at pl
  have fold : S.P*(star L*Z+star Z*L)*S.P = 2 • (S.P*star Z*g*Z*S.P) := by
    rw [mul_add,add_mul,←mul_assoc S.P (star L),pl,two_smul]
    simp only [mul_assoc,lp]
  dsimp only; change S.F*quadTerm (L-star L) (Z+star Z)*S.F=_ ∧ S.P*quadTerm (L-star L) (Z+star Z)*S.P=_
  rw [qeq]
  constructor
  · rw [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,ff.left,ff.right,vanish _ ee,zero_mul,sub_zero]
  · rw [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,vanish' _ ff,zero_mul,zero_sub,fold,two_smul]; module

end Split
end SynchronousBinary.Six.Front
