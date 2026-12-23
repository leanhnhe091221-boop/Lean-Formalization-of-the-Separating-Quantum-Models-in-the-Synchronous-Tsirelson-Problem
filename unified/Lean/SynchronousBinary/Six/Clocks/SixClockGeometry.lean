import SynchronousBinary.Six.Analysis.SixLevelPenalty

/-! Model-independent geometric part of the five-row data. It forgets the
finite t companion but retains both matchings, the exact shift, and the root
mass. This form can be transported through a trace limit. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open VonNeumannOrder
open scoped ComplexOrder CStarAlgebra Ring
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

structure Geometry (M : VonNeumannAlgebra V) (σ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (γ r d α : ℝ) where
  S : Split M.toStarSubalgebra
  D : M.toStarSubalgebra
  X : M.toStarSubalgebra
  Y : M.toStarSubalgebra
  dr : Rect S.E S.E D
  xr : Rect S.E S.E X
  yr : Rect S.F S.F Y
  dp : 0≤D
  xp : 0≤X
  yp : 0≤Y
  dl : d • S.E≤D
  xl : d • S.E≤X
  yl : d • S.F≤Y
  du : D≤S.E
  xu : X≤S.E
  yu : Y≤S.F
  recursion : X=γ • D-r • S.B
  m₀ : Matching M S.E S.F D Y
  m₁ : Matching M S.E S.F X Y
  trace₀ : (σ m₀.root).re=α
  trace₁ : (σ m₁.root).re=α
  eMass : (σ S.E).re=(1+α)/2
  T : PartialIsometry M
  ti : T.initial=S.E
  tf : T.final=S.E
  shift : star T.val*D*T.val=X
  forward : T.val*(S.E-m₁.root)=star m₀.v.val*m₁.v.val
  backward : star T.val*(S.E-m₀.root)=star m₁.v.val*m₀.v.val

variable {M : VonNeumannAlgebra V} {σ : M.toStarSubalgebra →ₚ[ℂ] ℂ}
variable {γ r d t α : ℝ}

def FiveFrame.geometry {H G C K B : M.toStarSubalgebra} (Z : FiveFrame M σ H G C K B γ r d t α) (p : IsStarProjection B) : Geometry M σ γ r d α := by
  let S := Z.split p
  have rect (p a : M.toStarSubalgebra) (s : IsSelfAdjoint p) (sa : IsSelfAdjoint a) (fix : p*a=a) : Rect p p a :=
    ⟨fix,by simpa only [star_mul,s.star_eq,sa.star_eq] using congrArg star fix⟩

  exact ⟨S,H⁺,G⁺,H⁻,rect _ _ S.eP.isSelfAdjoint (CFC.posPart_nonneg _).isSelfAdjoint (by change Z.E*H⁺=H⁺; simpa only [Z.e₀] using Z.S.ePos),
    rect _ _ S.eP.isSelfAdjoint (CFC.posPart_nonneg _).isSelfAdjoint (by change Z.E*G⁺=G⁺; simpa only [Z.e₁] using Z.S'.ePos),
    rect _ _ S.fP.isSelfAdjoint (CFC.negPart_nonneg _).isSelfAdjoint (by change Z.F*H⁻=H⁻; simpa only [Z.f₀] using Z.S.fNeg),
    CFC.posPart_nonneg _,CFC.posPart_nonneg _,CFC.negPart_nonneg _,Z.bounds.1,Z.bounds.2.2.1,Z.bounds.2.2.2.2.1,Z.bounds.2.1,Z.bounds.2.2.2.1,Z.bounds.2.2.2.2.2,Z.shiftLaw,Z.m₀,Z.m₁,Z.rootMass₀,Z.rootMass₁,Z.mass,
    Z.T,Z.Ti,Z.Tf,Z.transport,Z.forward,Z.backward⟩

namespace Geometry
variable (G : Geometry M σ γ r d α)
abbrev di := cornerInverse G.S.E G.D
abbrev xi := cornerInverse G.S.E G.X
abbrev yi := cornerInverse G.S.F G.Y
abbrev xk := cornerInverse G.S.E (G.X+r • G.S.E)
abbrev yk := cornerInverse G.S.F (G.Y+r • G.S.F)
def W₀ := G.m₀.v.val * edge d (G.D+(1-G.S.E))
def W := G.m₁.v.val * CFC.sqrt (G.S.E-G.X^2)
def coeff (v u κ a b : ℝ) := coefficients G.S.E G.S.F G.D G.X G.Y G.W₀ G.W d v u κ a b

lemma dInv (d0 : 0<d) (d1 : d≤1) : CornerInverse G.S.E G.D G.di d := cornerInverse_spec _ _ G.S.eP G.dp.isSelfAdjoint G.dr.left d0 d1 G.dl
lemma xInv (d0 : 0<d) (d1 : d≤1) : CornerInverse G.S.E G.X G.xi d := cornerInverse_spec _ _ G.S.eP G.xp.isSelfAdjoint G.xr.left d0 d1 G.xl
lemma yInv (d0 : 0<d) (d1 : d≤1) : CornerInverse G.S.F G.Y G.yi d := cornerInverse_spec _ _ G.S.fP G.yp.isSelfAdjoint G.yr.left d0 d1 G.yl
lemma xShiftInv (d0 : 0<d) (d1 : d≤1) (r0 : 0≤r) : CornerInverse G.S.E (G.X+r • G.S.E) G.xk d :=
  cornerInverse_spec _ _ G.S.eP (G.xp.isSelfAdjoint.add ((IsSelfAdjoint.all r).smul G.S.eP.isSelfAdjoint))
    (by rw [mul_add,G.xr.left,mul_smul_comm,G.S.eP.isIdempotentElem.eq]) d0 d1 (G.xl.trans (le_add_of_nonneg_right (smul_nonneg r0 G.S.eP.nonneg)))
lemma yShiftInv (d0 : 0<d) (d1 : d≤1) (r0 : 0≤r) : CornerInverse G.S.F (G.Y+r • G.S.F) G.yk d :=
  cornerInverse_spec _ _ G.S.fP (G.yp.isSelfAdjoint.add ((IsSelfAdjoint.all r).smul G.S.fP.isSelfAdjoint))
    (by rw [mul_add,G.yr.left,mul_smul_comm,G.S.fP.isIdempotentElem.eq]) d0 d1 (G.yl.trans (le_add_of_nonneg_right (smul_nonneg r0 G.S.fP.nonneg)))

lemma gram_edge (d0 : 0<d) (d1 : d≤1) (r0 : 0≤r) :
    gram₀ G.yi G.W=G.xi-G.X ∧ gram₀ G.yk G.W = r • G.S.E-G.X+(1-r^2) • G.xk := by
  have ix := G.xInv d0 d1; have iy := G.yInv d0 d1; have ik := G.xShiftInv d0 d1 r0
  have yk := G.yShiftInv d0 d1 r0
  have first := G.m₁.edge_resolvent G.S.eP G.xr G.xp G.xu 0 (i := G.xi) (j := G.yi) (by simpa using ix) (by simpa using iy)
  have second := G.m₁.edge_resolvent G.S.eP G.xr G.xp G.xu r ik yk
  refine ⟨first.trans ?_,second.trans ?_⟩
  · rw [sub_mul,ix.supported.1,sq,mul_assoc,ix.inverse.1,G.xr.right]
  · have alg : G.S.E-G.X^2 = (r • G.S.E-G.X)*(G.X+r • G.S.E)+(1-r^2) • G.S.E := by
      simp only [mul_add,sub_mul,smul_mul_assoc,mul_smul_comm,G.S.eP.isIdempotentElem.eq,G.xr.left,G.xr.right,sq]; module
    rw [alg,add_mul,mul_assoc,ik.inverse.1,sub_mul,smul_mul_assoc,G.S.eP.isIdempotentElem.eq,G.xr.right,smul_mul_assoc,ik.supported.1]

lemma inv_traces (tr : ∀ x y, σ (x*y)=σ (y*x)) (d0 : 0<d) (d1 : d≤1) :
    let τ := realPartTrace σ.toLinearMap
    τ G.di = τ G.yi+α ∧ τ G.xi=τ G.yi+α := by
  let τ := realPartTrace σ.toLinearMap
  have cyc (x y) : τ (x*y)=τ (y*x) := congrArg Complex.re (tr x y)
  exact ⟨(G.m₀.inverse_trace τ cyc G.S.eP (G.dInv d0 d1) (G.yInv d0 d1)).trans (congrArg (τ G.yi+·) G.trace₀),
    (G.m₁.inverse_trace τ cyc G.S.eP (G.xInv d0 d1) (G.yInv d0 d1)).trans (congrArg (τ G.yi+·) G.trace₁)⟩

end Geometry
end SynchronousBinary.Six.Front
