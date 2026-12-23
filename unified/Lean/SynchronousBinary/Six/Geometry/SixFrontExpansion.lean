import SynchronousBinary.Six.Geometry.SixCoefficientTrace

/-! An explicit quartic estimate for the trace of the actual L_t tested by row
six. The coefficients here use the exact companion edge at t (not a fictitious
independent variable); `frame_edges` controls its replacement by the limiting
edge. All smallness conditions and the error constant use only the fixed scalar
parameters. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
noncomputable section
namespace SynchronousBinary.Six.Front
open VonNeumannOrder
open scoped CStarAlgebra ComplexOrder Ring
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
private theorem rect_sub {p q a b : A} (r : Rect p q a) (s : Rect p q b) : Rect p q (a-b) :=
  ⟨by rw [mul_sub,r.left,s.left],by rw [sub_mul,r.right,s.right]⟩

private theorem coefficients_placed (S : Split A) (D X Y W₀ W₁ : A) (d v u κ a b : ℝ) (d0 : 0<d) (d1 : d≤1)
    (dr : Rect S.E S.E D) (xr : Rect S.E S.E X) (yr : Rect S.F S.F Y) (wr : Rect S.F S.E W₀) (wr' : Rect S.F S.E W₁)
    (dp : 0≤D) (xp : 0≤X) (yp : 0≤Y) (dl : d • S.E≤D) (xl : d • S.E≤X) (yl : d • S.F≤Y) :
    Placed S (coefficients S.E S.F D X Y W₀ W₁ d v u κ a b) := by
  let di := cornerInverse S.E D; let xi := cornerInverse S.E X; let yi := cornerInverse S.F Y
  have sd := cornerInverse_spec _ _ S.eP dp.isSelfAdjoint dr.left d0 d1 dl
  have sx := cornerInverse_spec _ _ S.eP xp.isSelfAdjoint xr.left d0 d1 xl
  have sy := cornerInverse_spec _ _ S.fP yp.isSelfAdjoint yr.left d0 d1 yl
  have er : Rect S.E S.E S.E := ⟨S.eP.isIdempotentElem.eq,S.eP.isIdempotentElem.eq⟩
  have fr : Rect S.F S.F S.F := ⟨S.fP.isIdempotentElem.eq,S.fP.isIdempotentElem.eq⟩
  have d' : Rect S.E S.E di := ⟨sd.supported.1,sd.supported.2⟩
  have x' : Rect S.E S.E xi := ⟨sx.supported.1,sx.supported.2⟩
  have y' : Rect S.F S.F yi := ⟨sy.supported.1,sy.supported.2⟩
  constructor
  · exact rect_sub ((x'.smul v).add (d'.smul _)) (xr.smul _)
  · exact (rect_sub ((er.smul a).add (dr.smul b)) (xr.smul _)).add (x'.smul _)
  · exact y'.smul _
  · exact rect_sub (fr.smul _) (y'.smul _)
  · exact wr'.smul _
  · exact (wr.smul _).add (wr'.smul _)
  · exact (((IsSelfAdjoint.all v).smul sx.positive.isSelfAdjoint).add ((IsSelfAdjoint.all _).smul sd.positive.isSelfAdjoint)).sub ((IsSelfAdjoint.all _).smul xp.isSelfAdjoint)
  · exact (((((IsSelfAdjoint.all a).smul S.eP.isSelfAdjoint).add ((IsSelfAdjoint.all b).smul dp.isSelfAdjoint)).sub ((IsSelfAdjoint.all _).smul xp.isSelfAdjoint)).add ((IsSelfAdjoint.all _).smul sx.positive.isSelfAdjoint))
  · exact (IsSelfAdjoint.all _).smul sy.positive.isSelfAdjoint
  · exact ((IsSelfAdjoint.all a).smul S.fP.isSelfAdjoint).sub ((IsSelfAdjoint.all _).smul sy.positive.isSelfAdjoint)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {M : VonNeumannAlgebra V} {τ : M.toStarSubalgebra →ₚ[ℂ] ℂ}

/-- Three-band decomposition of the competitor, retaining the particular digit B. -/
def FiveFrame.split {H G C K B : M.toStarSubalgebra} {γ r d t α : ℝ} (Z : FiveFrame M τ H G C K B γ r d t α)
    (p : IsStarProjection B) : Split M.toStarSubalgebra :=
  ⟨Z.E,Z.F,B,(Z.e₀ ▸ Z.S.eproj),(Z.f₀ ▸ Z.S.fproj),p,(by rw [←Z.e₀,←Z.f₀,Z.S.sum]),Z.bLe⟩

theorem actual_trace_expansion (unit : τ 1=1) (tr : ∀ x y,τ (x*y)=τ (y*x)) (Q : Fin 5 → M.toStarSubalgebra) (hp : ∀ i,IsStarProjection (Q i))
    (γ r d t α v u κ a b : ℝ) (r0 : 0<r) (t0 : 0<t) (td : t<d) (d1 : d<1)
    (Z : FiveFrame M τ (biased (Q 0) (Q 1) d) (biased (Q 2) (Q 3) t) (companion (Q 0) (Q 1) d) (companion (Q 2) (Q 3) t) (Q 4) γ r d t α)
    (aff : verticalAffine γ r (biased (Q 0) (Q 1) d) (biased (Q 2) (Q 3) t) (Q 4)= -(biased (Q 0) (Q 1) d)⁻)
    (smallD : eBound d (frameBound d v u κ a b)*t^2 ≤ d/2) (smallR : eBound d (frameBound d v u κ a b)*t^2 ≤ r/2) :
    let H := biased (Q 0) (Q 1) d; let G := biased (Q 2) (Q 3) t; let Y := H⁻
    let C := companion (Q 0) (Q 1) d; let K := companion (Q 2) (Q 3) t
    let S := Z.split (hp 4); let g := cornerInverse Z.F Y; let k := cornerInverse Z.F (Y+r • Z.F)
    let cf := coefficients Z.E Z.F H⁺ G⁺ Y (Z.F*C*Z.E) (Z.F*K*Z.E) d v u κ a b
    let ρ := realPartTrace τ.toLinearMap; let m := frameBound d v u κ a b
    |ρ (pencil 1 Q γ r d t v u κ a b)⁺ - (ρ Y+t^2*J₂ ρ S g k cf+t^3*J₃ ρ S g k cf+t^2*ρ (K₂ S g cf+t • K₃ S g cf)⁺)| ≤
       (fourthBound d r m+3*d⁻¹*m^2)*t^4 := by
  let H := biased (Q 0) (Q 1) d; let G := biased (Q 2) (Q 3) t
  let C := companion (Q 0) (Q 1) d; let K := companion (Q 2) (Q 3) t
  let S := Z.split (hp 4)
  have D0 : Z.E*H⁺=H⁺ := Z.e₀ ▸ Z.S.ePos
  have X0 : Z.E*G⁺=G⁺ := Z.e₁ ▸ Z.S'.ePos
  have Y0 : Z.F*H⁻=H⁻ := Z.f₀ ▸ Z.S.fNeg
  have rect (p A : M.toStarSubalgebra) (sp : IsSelfAdjoint p) (sa : IsSelfAdjoint A) (le : p*A=A) : Rect p p A :=
    ⟨le,by simpa only [star_mul,sa.star_eq,sp.star_eq] using congrArg star le⟩
  have D' := rect Z.E H⁺ S.eP.isSelfAdjoint (CFC.posPart_nonneg _).isSelfAdjoint D0
  have X' := rect Z.E G⁺ S.eP.isSelfAdjoint (CFC.posPart_nonneg _).isSelfAdjoint X0
  have Y' := rect Z.F H⁻ S.fP.isSelfAdjoint (CFC.negPart_nonneg _).isSelfAdjoint Y0
  have off (A : M.toStarSubalgebra) : Rect S.F S.E (Z.F*A*Z.E) := ⟨by change Z.F*(Z.F*A*Z.E)=_; rw [←mul_assoc,←mul_assoc,show Z.F*Z.F=Z.F from S.fP.isIdempotentElem.eq],
    by change (Z.F*A*Z.E)*Z.E=_; rw [mul_assoc,show Z.E*Z.E=Z.E from S.eP.isIdempotentElem.eq]⟩
  obtain ⟨dl,du,xl,xu,yl,_⟩ := Z.bounds
  have bC : ‖Z.F*C*Z.E‖ ≤ 5 := (sandwich _ _ S.fP S.eP _).trans (companion_bound _ _ (hp 0) (hp 1) (t0.trans td).le d1.le)
  have bK : ‖Z.F*K*Z.E‖ ≤ 5 := (sandwich _ _ S.fP S.eP _).trans (companion_bound _ _ (hp 2) (hp 3) t0.le (td.trans d1).le)
  let cf := coefficients Z.E Z.F H⁺ G⁺ H⁻ (Z.F*C*Z.E) (Z.F*K*Z.E) d v u κ a b
  have place : Placed S cf := coefficients_placed S _ _ _ _ _ d v u κ a b (t0.trans td) d1.le D' X' Y' (off C) (off K)
    (CFC.posPart_nonneg _) (CFC.posPart_nonneg _) (CFC.negPart_nonneg _) dl xl yl
  have bound := coefficients_bound S.eP S.fP (t0.trans td) d1.le D' X' Y' (CFC.posPart_nonneg _) (CFC.posPart_nonneg _) (CFC.negPart_nonneg _) dl xl yl du xu bC bK v u κ a b
  dsimp only
  rw [actual_pencil_blocks Q hp γ r d t α v u κ a b t0 td d1 Z aff]
  exact coefficient_trace M τ unit tr S H⁻ (CFC.negPart_nonneg _).isSelfAdjoint Y' cf place (t0.trans td) d1.le r0 t0.le (td.trans d1).le yl bound smallD smallR

end SynchronousBinary.Six.Front
