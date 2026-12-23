import SynchronousBinary.Six.Analysis.SixLimitFields

/-! Preservation of the *entire* five-row clock geometry in a single flattened
matrix ultraproduct. No preservation of discontinuous spectral projections is
needed: the two unpaired projections, with their exact masses, are carried as
part of the tuple. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
noncomputable section
namespace SynchronousBinary.Six.Front.DoubleLimit
open MatrixAnalysis VonNeumannOrder Filter
open scoped CStarAlgebra ComplexOrder Topology
variable {γ r d α : ℝ} {C : ℕ → MatrixClock γ r d α}

lemma Related.trace_const {f x} (p : Related C f x) {a : ℝ} (h : ∀ i,((C i).τ (f i)).re=a) : ((trace C) x).re=a := by
  have t := p.realTrace; simp only [h] at t; exact tendsto_nhds_unique t tendsto_const_nhds

private lemma matching_image {e f u y : ∀ i,Fib C i} {E F X Y : Target C}
    (hE : Related C e E) (hF : Related C f F) (hX : Related C u X) (hY : Related C y Y)
    (m : ∀ i,Matching (C i).M (e i) (f i) (u i) (y i)) :
    ∃ q : Matching (ambient C) E F X Y, Related C (fun i=>(m i).v.val) q.v.val ∧ Related C (fun i=>(m i).root) q.root := by
  obtain ⟨v,vh⟩ := Related.bounded (C := C) (fun i=>(m i).v.val) (fun i=>partial_norm (m i).v)
  obtain ⟨z,zh⟩ := Related.bounded (C := C) (fun i=>(m i).root) (fun i=>IsStarProjection.norm_le _ (m i).hp)
  let V : PartialIsometry (ambient C) := ⟨v,(vh.mul (vh.star'.mul vh)).eq vh (fun i=>(m i).v.triple)⟩
  exact ⟨⟨V,z,zh.projection (fun i=>(m i).hp),zh.le hE (fun i=>(m i).le),(hX.mul zh).eq zh (fun i=>(m i).at_one),
    (vh.star'.mul vh).eq (hE.sub zh) (fun i=>(m i).initial),(vh.mul vh.star').eq hF (fun i=>(m i).final),
    (vh.mul hX).eq (hY.mul vh) (fun i=>(m i).intertwine)⟩,vh,zh⟩

structure LimitGeometry (C : ℕ → MatrixClock γ r d α) where
  G : Geometry (ambient C) (trace C) γ r d α
  e : Related C (fun i=>(C i).G.S.E) G.S.E
  f : Related C (fun i=>(C i).G.S.F) G.S.F
  b : Related C (fun i=>(C i).G.S.B) G.S.B
  base : Related C (fun i=>(C i).G.D) G.D
  next : Related C (fun i=>(C i).G.X) G.X
  vert : Related C (fun i=>(C i).G.Y) G.Y
  m₀ : Related C (fun i=>(C i).G.m₀.v.val) G.m₀.v.val
  m₁ : Related C (fun i=>(C i).G.m₁.v.val) G.m₁.v.val
  t : Related C (fun i=>(C i).G.T.val) G.T.val

theorem exists_geometry (C : ℕ → MatrixClock γ r d α) : Nonempty (LimitGeometry C) := by
  let G (i : ℕ) := (C i).G
  obtain ⟨E,e⟩ := Related.bounded (C := C) (fun i=>(G i).S.E) (fun i=>IsStarProjection.norm_le _ (G i).S.eP)
  obtain ⟨F,f⟩ := Related.bounded (C := C) (fun i=>(G i).S.F) (fun i=>IsStarProjection.norm_le _ (G i).S.fP)
  obtain ⟨B,b⟩ := Related.bounded (C := C) (fun i=>(G i).S.B) (fun i=>IsStarProjection.norm_le _ (G i).S.bP)
  let S : Split (Target C) := ⟨E,F,B,e.projection (fun i=>(G i).S.eP),f.projection (fun i=>(G i).S.fP),b.projection (fun i=>(G i).S.bP),
    (e.add f).eq Related.one (fun i=>(G i).S.sum),b.le e (fun i=>(G i).S.sub)⟩
  have norm1 {i : ℕ} {z : Fib C i} (p : 0≤z) {a : Fib C i} (h : z≤a) (ep : IsStarProjection a) : ‖z‖≤1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ p).mpr (h.trans ep.le_one)
  obtain ⟨D,base⟩ := Related.bounded (C := C) (fun i=>(G i).D) (fun i=>norm1 (G i).dp (G i).du (G i).S.eP)
  obtain ⟨X,nxt⟩ := Related.bounded (C := C) (fun i=>(G i).X) (fun i=>norm1 (G i).xp (G i).xu (G i).S.eP)
  obtain ⟨Y,vert⟩ := Related.bounded (C := C) (fun i=>(G i).Y) (fun i=>norm1 (G i).yp (G i).yu (G i).S.fP)
  have rect {x y : ∀ i,Fib C i} {p z : Target C} (hp : Related C x p) (hz : Related C y z) (h : ∀ i,Rect (x i) (x i) (y i)) : Rect p p z :=
    ⟨(hp.mul hz).eq hz (fun i=>(h i).left),(hz.mul hp).eq hz (fun i=>(h i).right)⟩
  obtain ⟨m₀,v₀,z₀⟩ := matching_image e f base vert (fun i=>(G i).m₀); obtain ⟨m₁,v₁,z₁⟩ := matching_image e f nxt vert (fun i=>(G i).m₁)
  obtain ⟨t,ht⟩ := Related.bounded (C := C) (fun i=>(G i).T.val) (fun i=>partial_norm (G i).T)
  let T : PartialIsometry (ambient C) := ⟨t,(ht.mul (ht.star'.mul ht)).eq ht (fun i=>(G i).T.triple)⟩
  let L : Geometry (ambient C) (trace C) γ r d α := ⟨S,D,X,Y,rect e base (fun i=>(G i).dr),rect e nxt (fun i=>(G i).xr),rect f vert (fun i=>(G i).yr),
    base.nonneg (fun i=>(G i).dp),nxt.nonneg (fun i=>(G i).xp),vert.nonneg (fun i=>(G i).yp),
    (e.smul d).le base (fun i=>(G i).dl),(e.smul d).le nxt (fun i=>(G i).xl),(f.smul d).le vert (fun i=>(G i).yl),
    base.le e (fun i=>(G i).du),nxt.le e (fun i=>(G i).xu),vert.le f (fun i=>(G i).yu),
    nxt.eq ((base.smul γ).sub (b.smul r)) (fun i=>(G i).recursion),m₀,m₁,z₀.trace_const (fun i=>(G i).trace₀),z₁.trace_const (fun i=>(G i).trace₁),e.trace_const (fun i=>(G i).eMass),
    T,(ht.star'.mul ht).eq e (fun i=>(G i).ti),(ht.mul ht.star').eq e (fun i=>(G i).tf),((ht.star'.mul base).mul ht).eq nxt (fun i=>(G i).shift),
    (ht.mul (e.sub z₁)).eq (v₀.star'.mul v₁) (fun i=>(G i).forward),(ht.star'.mul (e.sub z₀)).eq (v₁.star'.mul v₀) (fun i=>(G i).backward)⟩
  exact ⟨⟨L,e,f,b,base,nxt,vert,v₀,v₁,ht⟩⟩

end SynchronousBinary.Six.Front.DoubleLimit
