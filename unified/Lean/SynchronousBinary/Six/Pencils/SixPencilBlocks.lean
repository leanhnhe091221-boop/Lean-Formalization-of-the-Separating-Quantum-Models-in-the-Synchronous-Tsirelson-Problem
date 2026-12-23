import SynchronousBinary.Six.Analysis.SixFrameEdges
import SynchronousBinary.Six.Analysis.SixThreeBlockTrace

/-! Exact blocks of the manuscript's sixth affine pencil in the recovered
coordinates. Keeping W₁ at positive t makes the decomposition exact; its
replacement by W at cubic accuracy is controlled by `frame_edges`. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Six.Front
open scoped ComplexOrder CStarAlgebra Ring
open VonNeumannOrder
variable {A : Type*} [CStarAlgebra A]

def compress (p q : A) : A →ₗ[ℝ] A where
  toFun x := p*x*q
  map_add' _ _ := by rw [mul_add,add_mul]
  map_smul' _ _ := by rw [mul_smul_comm,smul_mul_assoc]; rfl

/-- M,N are the second- and third-order horizontal coefficients, U,V the
vertical coefficients, and A₁,A₂ the two off-diagonal coefficients. -/
structure Coefficients (A : Type*) where
  M : A
  N : A
  U : A
  V : A
  L : A
  Z : A

def Coefficients.diagonalAt {A : Type*} [AddCommGroup A] [Module ℝ A] (C : Coefficients A) (t : ℝ) :=
  t^2 • (C.M+C.U) + t^3 • (C.N+C.V)
def Coefficients.offAt {A : Type*} [AddCommGroup A] [Module ℝ A] (C : Coefficients A) (t : ℝ) := t • C.L+t^2 • C.Z

def coefficients (E F D X Y W₀ W₁ : A) (d v u κ a b : ℝ) : Coefficients A :=
  let xi := cornerInverse E X; let di := cornerInverse E D; let yi := cornerInverse F Y
  ⟨v • xi+(u*d) • di-v^2 • X, a • E + b • D-(2*v*κ) • X + κ • xi,
    -(v+u*d) • yi, a • F-κ • yi, v • W₁, u • W₀+κ • W₁⟩

private theorem four_blocks (E F x : A) (sum : E+F=1) (sx : IsSelfAdjoint x) (se : IsSelfAdjoint E) (sf : IsSelfAdjoint F) :
    x=compress E E x+compress F F x+(compress F E x+star (compress F E x)) := by
  calc _ = (E+F)*x*(E+F) := by rw [sum,one_mul,mul_one]
       _ = _ := by simp only [compress,LinearMap.coe_mk,AddHom.coe_mk,add_mul,mul_add,star_mul,se.star_eq,sf.star_eq,sx.star_eq,mul_assoc]; abel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {M : VonNeumannAlgebra V} {τ : M.toStarSubalgebra →ₚ[ℂ] ℂ}

theorem actual_pencil_blocks (Q : Fin 5 → M.toStarSubalgebra) (hp : ∀ i,IsStarProjection (Q i)) (γ r d t α v u κ a b : ℝ)
    (t0 : 0<t) (td : t<d) (d1 : d<1) (Z : FiveFrame M τ (biased (Q 0) (Q 1) d) (biased (Q 2) (Q 3) t)
      (companion (Q 0) (Q 1) d) (companion (Q 2) (Q 3) t) (Q 4) γ r d t α)
    (aff : verticalAffine γ r (biased (Q 0) (Q 1) d) (biased (Q 2) (Q 3) t) (Q 4)= -(biased (Q 0) (Q 1) d)⁻) :
    let H := biased (Q 0) (Q 1) d; let G := biased (Q 2) (Q 3) t
    let C := companion (Q 0) (Q 1) d; let K := companion (Q 2) (Q 3) t
    let B := coefficients Z.E Z.F H⁺ G⁺ H⁻ (Z.F*C*Z.E) (Z.F*K*Z.E) d v u κ a b
    pencil 1 Q γ r d t v u κ a b = H⁻-r • Q 4+B.diagonalAt t+(B.offAt t+star (B.offAt t)) := by
  let H := biased (Q 0) (Q 1) d; let G := biased (Q 2) (Q 3) t
  let C := companion (Q 0) (Q 1) d; let K := companion (Q 2) (Q 3) t
  let E := Z.E; let F := Z.F
  let W₀ := F*C*E; let W₁ := F*K*E
  have eh : H+H⁻=H⁺ := eq_add_of_sub_eq (CFC.posPart_sub_negPart H (biased_selfAdjoint _ _ (hp _) (hp _) _)) |>.symm
  have eg : G+H⁻=G⁺ := by change G+(biased (Q 0) (Q 1) d)⁻=G⁺; rw [Z.commonNeg]; exact (eq_add_of_sub_eq (CFC.posPart_sub_negPart G (biased_selfAdjoint _ _ (hp _) (hp _) _))).symm
  have se : IsSelfAdjoint E := by change IsSelfAdjoint Z.E; rw [←Z.e₀]; exact Z.S.eproj.isSelfAdjoint
  have sf : IsSelfAdjoint F := by change IsSelfAdjoint Z.F; rw [←Z.f₀]; exact Z.S.fproj.isSelfAdjoint
  have sum : E+F=1 := by simpa only [Z.e₀,Z.f₀] using Z.S.sum
  have sc : IsSelfAdjoint C := ((hp 0).isSelfAdjoint.add (hp 1).isSelfAdjoint |>.sub (IsSelfAdjoint.one _)).add ((IsSelfAdjoint.all d).smul ((hp 0).isSelfAdjoint.sub (hp 1).isSelfAdjoint))
  have sk : IsSelfAdjoint K := ((hp 2).isSelfAdjoint.add (hp 3).isSelfAdjoint |>.sub (IsSelfAdjoint.one _)).add ((IsSelfAdjoint.all t).smul ((hp 2).isSelfAdjoint.sub (hp 3).isSelfAdjoint))
  obtain ⟨ce,cf,ke,kf,_,_,_⟩ := frame_edges Q hp γ r d t α t0 td d1 Z
  have cc := four_blocks E F C sum sc se sf
  have kk := four_blocks E F K sum sk se sf
  change C=E*C*E+F*C*F+(W₀+star W₀) at cc
  change K=E*K*E+F*K*F+(W₁+star W₁) at kk
  rw [ce,cf] at cc; rw [ke,kf] at kk
  let Y := -(verticalAffine γ r H G (Q 4))
  have yy : Y=H⁻ := by change -verticalAffine _ _ _ _ _=_; rw [aff,neg_neg]
  change Y-r • Q 4 + (v*t) • K + t^2 • (u • C+κ • K-v^2 • (G+Y)) + t^3 • (a • 1+b • (H+Y)-(2*v*κ) • (G+Y)) =
    H⁻-r • Q 4 + (coefficients E F H⁺ G⁺ H⁻ W₀ W₁ d v u κ a b).diagonalAt t + _
  rw [yy,eh,eg,cc,kk]
  change _ = H⁻-r • Q 4 + (coefficients E F H⁺ G⁺ H⁻ W₀ W₁ d v u κ a b).diagonalAt t +
    ((coefficients E F H⁺ G⁺ H⁻ W₀ W₁ d v u κ a b).offAt t+star ((coefficients E F H⁺ G⁺ H⁻ W₀ W₁ d v u κ a b).offAt t))
  dsimp only [Coefficients.diagonalAt,Coefficients.offAt,coefficients]
  rw [show a • (1:M.toStarSubalgebra)=a • (E+F) by rw [sum]]
  simp only [star_smul,star_trivial,star_add]; module

end SynchronousBinary.Six.Front
