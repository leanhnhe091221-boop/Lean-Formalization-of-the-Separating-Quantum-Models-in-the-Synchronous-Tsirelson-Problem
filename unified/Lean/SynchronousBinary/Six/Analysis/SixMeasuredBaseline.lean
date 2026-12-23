import SynchronousBinary.Six.Analysis.SixQuadraticDefect

/-! Equality of two five-row Gram tables fixes the vertical trace and the
entire baseline in the sixth test, including both digit--inverse pairings.
It does not fix the Woodbury penalty. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open scoped CStarAlgebra ComplexOrder
variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V']

/-- A realization with the two completed matchings and the common negative-part
identity. This structure does not impose factoriality or matrix approximability. -/
structure Rows (M : VonNeumannAlgebra V) (σ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (γ r d t α : ℝ) where
  Q : Fin 5 → M.toStarSubalgebra
  proj : ∀ i,IsStarProjection (Q i)
  frame : FiveFrame M σ (biased (Q 0) (Q 1) d) (biased (Q 2) (Q 3) t)
    (companion (Q 0) (Q 1) d) (companion (Q 2) (Q 3) t) (Q 4) γ r d t α
  affine : verticalAffine γ r (biased (Q 0) (Q 1) d) (biased (Q 2) (Q 3) t) (Q 4)= -(biased (Q 0) (Q 1) d)⁻

variable {M : VonNeumannAlgebra V} {M' : VonNeumannAlgebra V'} {σ : M.toStarSubalgebra →ₚ[ℂ] ℂ} {μ : M'.toStarSubalgebra →ₚ[ℂ] ℂ}
variable {γ r d t α : ℝ}
namespace Rows
variable (R : Rows M σ γ r d t α)
abbrev geometry := R.frame.geometry (R.proj 4)
abbrev trace := realPartTrace σ.toLinearMap

def reading (v u κ a b : ℝ) := R.geometry.trace (pencil 1 R.Q γ r d t v u κ a b)⁺

lemma inverse_measurements (tr : ∀ a b,σ (a*b)=σ (b*a)) (t0 : 0<t) (td : t<d) (d1 : d<1) :
    let G := R.geometry; let ρ := G.trace; let Q := R.Q
    ρ (Q 4*companion (Q 0) (Q 1) d)=d*ρ (G.S.B*G.di) ∧
    ρ (Q 4*companion (Q 2) (Q 3) t)=t*ρ (G.S.B*G.xi) := by
  let G := R.geometry; let ρ := G.trace
  have cyc (a b) : ρ (a*b)=ρ (b*a) := congrArg Complex.re (tr a b)
  have cut (C Y : M.toStarSubalgebra) (s : ℝ) (eq : G.S.E*C*G.S.E=s • Y) : ρ (G.S.B*C)=s*ρ (G.S.B*Y) := by
    have h : ρ (G.S.B*(G.S.E*C*G.S.E))=ρ (G.S.B*C) := by rw [←mul_assoc,←mul_assoc,G.S.be,cyc _ G.S.E,←mul_assoc,G.S.eb]
    rw [←h,eq,mul_smul_comm,map_smul,smul_eq_mul]
  obtain ⟨h,_,k,_⟩ := frame_edges R.Q R.proj γ r d t α t0 td d1 R.frame
  exact ⟨cut _ _ d h,cut _ _ t k⟩

/-- Scale-independent entries which survive the five-row measurement. In particular,
this can be passed to a limit *without* dividing by a vanishing bias t. -/
structure Observed (G : Geometry M σ γ r d α) (G' : Geometry M' μ γ r d α) : Prop where
  y : G.trace G.Y=G'.trace G'.Y
  x : G.trace G.X=G'.trace G'.X
  digit : G.trace G.S.B=G'.trace G'.S.B
  di : G.trace (G.S.B*G.di)=G'.trace (G'.S.B*G'.di)
  xi : G.trace (G.S.B*G.xi)=G'.trace (G'.S.B*G'.xi)

theorem matched_readings (S : Rows M' μ γ r d t α) (tr : ∀ a b,σ (a*b)=σ (b*a)) (tr' : ∀ a b,μ (a*b)=μ (b*a))
    (unit : σ 1=μ 1) (matchQ : ∀ i j,σ (R.Q i*R.Q j)=μ (S.Q i*S.Q j)) (t0 : 0<t) (td : t<d) (d1 : d<1) :
    Observed R.geometry S.geometry := by
  let τ := R.geometry.trace; let τ' := S.geometry.trace
  have m (i j) : τ (R.Q i*R.Q j)=τ' (S.Q i*S.Q j) := congrArg Complex.re (matchQ i j)
  have l (i) : τ (R.Q i)=τ' (S.Q i) := by simpa only [(R.proj i).isIdempotentElem.eq,(S.proj i).isIdempotentElem.eq] using m i i
  have un : τ 1=τ' 1 := congrArg Complex.re unit
  have H (i j : Fin 5) (s : ℝ) : Paired R.Q S.Q (biased (R.Q i) (R.Q j) s) (biased (S.Q i) (S.Q j) s) :=
    ((Paired.gen i).sub (.gen j)).add (.smul s (((Paired.gen i).add (.gen j)).sub .one))
  have C (i j : Fin 5) (s : ℝ) : Paired R.Q S.Q (companion (R.Q i) (R.Q j) s) (companion (S.Q i) (S.Q j) s) :=
    (((Paired.gen i).add (.gen j)).sub .one).add (.smul s ((Paired.gen i).sub (.gen j)))
  have aff : Paired R.Q S.Q (verticalAffine γ r (biased (R.Q 0) (R.Q 1) d) (biased (R.Q 2) (R.Q 3) t) (R.Q 4))
      (verticalAffine γ r (biased (S.Q 0) (S.Q 1) d) (biased (S.Q 2) (S.Q 3) t) (S.Q 4)) :=
    .smul _ (((Paired.smul γ (H 0 1 d)).sub (H 2 3 t)).sub (.smul r (.gen 4)))
  have eqy := aff.linear τ τ' l un
  rw [R.affine,S.affine,map_neg,map_neg,neg_inj] at eqy
  have xx (F : Rows M σ γ r d t α) : F.geometry.X=biased (F.Q 2) (F.Q 3) t+F.geometry.Y := by
    change (biased ..)⁺=_+(biased (F.Q 0) (F.Q 1) d)⁻
    rw [F.frame.commonNeg,←sub_eq_iff_eq_add]; exact CFC.posPart_sub_negPart _ (biased_selfAdjoint _ _ (F.proj 2) (F.proj 3) t)
  have xx' : S.geometry.X=biased (S.Q 2) (S.Q 3) t+S.geometry.Y := by
    change (biased ..)⁺=_+(biased (S.Q 0) (S.Q 1) d)⁻
    rw [S.frame.commonNeg,←sub_eq_iff_eq_add]; exact CFC.posPart_sub_negPart _ (biased_selfAdjoint _ _ (S.proj 2) (S.proj 3) t)
  have eqx : τ R.geometry.X=τ' S.geometry.X := by rw [xx,xx',map_add,map_add,(H 2 3 t).linear τ τ' l un]; exact congrArg (_+·) eqy
  obtain ⟨dR,tR⟩ := R.inverse_measurements tr t0 td d1; obtain ⟨dS,tS⟩ := S.inverse_measurements tr' t0 td d1
  have bc (i j : Fin 5) (z : ℝ) := (Paired.gen 4).gram τ τ' m l un (C i j z)
  have di := mul_left_cancel₀ (t0.trans td).ne' (dR.symm.trans ((bc 0 1 d).trans dS))
  have xi := mul_left_cancel₀ t0.ne' (tR.symm.trans ((bc 2 3 t).trans tS))
  exact ⟨eqy,eqx,l 4,di,xi⟩

/-- Exact cancellation of the scale-zero and scale-two table terms. Only the
pairwise moments are compared between the two (potentially unrelated) algebras. -/
theorem matched_baseline (S : Rows M' μ γ r d t α) (tr : ∀ a b,σ (a*b)=σ (b*a)) (tr' : ∀ a b,μ (a*b)=μ (b*a))
    (unit : σ 1=μ 1) (matchQ : ∀ i j,σ (R.Q i*R.Q j)=μ (S.Q i*S.Q j)) (t0 : 0<t) (td : t<d) (d1 : d<1) (v u : ℝ) :
    R.geometry.trace R.geometry.Y=S.geometry.trace S.geometry.Y ∧ R.geometry.constantTerm v u=S.geometry.constantTerm v u := by
  have o := R.matched_readings S tr tr' unit matchQ t0 td d1
  refine ⟨o.y,?_⟩; unfold Geometry.constantTerm; rw [o.xi,o.di,o.x,o.digit]

end Rows
end SynchronousBinary.Six.Front
