import SynchronousBinary.Six.Analysis.SixSourcePathScore

/-! End of the finite-path comparison: the tested source score is the concrete
tridiagonal path over the input PVMs. The competitor score is the *same* scalar
path formula over two PVMs in one actual matrix ultraproduct corner, with its
normalized trace. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
noncomputable section
namespace SynchronousBinary.Six.Word.Atlas
open Front Flow MatrixAnalysis Filter Finset SynchronousBinary.Six.Path
open scoped CStarAlgebra ComplexOrder Classical
variable {m N : ℕ} {W : AlgebraicWord m N} {S T : Finset ℕ} (A : Atlas W S T) (i₀ : S) (j₀ : T)

/-- A normalized corner path score, written without identifying the
(nonunital in the ambient space) corner with another Hilbert space. -/
def CornerComparison (A₀ : FiniteModel) (F : Resolution S (Coeff A₀)) (E : Resolution T (Coeff A₀)) (M d : ℝ) (a : ℕ) (ak : a≤A.K) (mp : 0<M) (bounds : A.Bounds i₀ j₀ M)
    (vu a' b c : ℝ) : Prop :=
  let C := A.chart i₀ j₀ a M ak mp bounds
  ∃ (k : ℕ → ℕ) (hk : ∀ n,0<k n) (U : Ultrafilter ℕ), (U : Filter ℕ)≤atTop ∧
  let N := matrixVonNeumannAlgebra k hk U; let σ := matrixFinitePositiveTrace k hk U; let τ := realPartTrace σ.toLinearMap
  ∃ (e : N.toStarSubalgebra) (_p : IsStarProjection e),0<τ e ∧
    ∃ (L : CornerPVM e S) (R : CornerPVM e T),
      positiveScore (realPartTrace A₀.trace.toLinearMap) (pathMatrix (C.sites (fullPVM F) (fullPVM E) i₀ j₀) d vu a' b c) ≤
      positiveScore τ (pathMatrix (C.sites L R i₀ j₀) d vu a' b c)/(τ e)

/-- No parameter is chosen after seeing which of the competitor labels have
positive trace. Both sites of each edge are compressed before taking its
positive part. -/
theorem compare_chart {A₀ : FiniteModel} {F : Resolution S (Coeff A₀)} {E : Resolution T (Coeff A₀)} {δ : ℝ} (test : A.LabeledRealization A₀ F E i₀ j₀ δ) :
    ∃ (a : ℕ) (M d : ℝ) (ak : a≤A.K) (mp : 0<M) (bounds : A.Bounds i₀ j₀ M),0<a ∧ 8*A.u≤a ∧ 1<M ∧ 9/2≤(W.α-1)*M ∧
      0<d ∧ d<1 ∧ d≤δ ∧ (∀ i j,backwards (A.word i j) W.gamma (A.start i₀ j₀) a=M) ∧
      ∀ v a' b' c' : ℝ,0<v → v<1 → v≠1/2 → A.CornerComparison i₀ j₀ A₀ F E M d a ak mp bounds (v*(-(v*(1-v))*W.gamma⁻¹/d)) a' b' c' := by
  obtain ⟨a,M,d,ap,lo,ak,m1,scale,d0,d1,δd,g,P,seam,ys,bs,root,cap,id,dig,idx,test⟩ := test
  have mp : 0<M := zero_lt_one.trans m1
  have bounds : A.Bounds i₀ j₀ M := fun i j n h=>(ys i j n) ▸ cap i j n h
  refine ⟨a,M,d,ak,mp,bounds,ap,lo,m1,scale,d0,d1,δd,fun i j=>(ys i j a).symm.trans (root i j),?_⟩
  intro v a' b' c' v0 v1 half; let vu := v*(-(v*(1-v))*W.gamma⁻¹/d)
  obtain ⟨B,φ,src,pres,k,hk,U,top,G,obs,db,⟨p,q,ep⟩,cmp,C,unit,level,bit,⟨L,R,fields⟩⟩ := test v a' b' c' v0 v1 half
  let X := A.chart i₀ j₀ a M ak mp bounds
  let srcH := pathMatrix (X.sites (fullPVM F) (fullPVM E) i₀ j₀) d vu a' b' c'
  have sEq := A.source_score i₀ j₀ F E g P φ src ak mp bounds idx d0 d1.le p (fun i=>(ep i).1) pres seam ys bs id dig vu a' b' c'
  let mass := (Fintype.card (Site (Fin (A.K-1))):ℝ)⁻¹
  change src.G.trace (src.G.pathPencil vu a' b' c')⁺=mass*positiveScore (realPartTrace A₀.trace.toLinearMap) srcH at sEq
  have target : ∃ (F' : CornerPVM G.m₀.root S) (E' : CornerPVM G.m₀.root T), G.trace (G.pathPencil vu a' b' c')⁺=positiveScore G.trace (pathMatrix (X.sites F' E' i₀ j₀) d vu a' b' c') := by
    let relabel {I : Type} [Fintype I] (Z : CornerPVM C.root I) : CornerPVM G.m₀.root I := ⟨Z.proj,Z.projection,Z.orth,Z.total.trans unit⟩
    let F' := relabel L; let E' := relabel R
    refine ⟨F',E',tridiagonal_score G (matrixFiniteTrace_mul_comm k hk U) q (fun i=>(ep i).2) d0 d1.le (X.sites F' E' i₀ j₀) ?_ ?_ ..⟩
    · intro i; rw [←level i.val i.isLt.le,X.read_level]; have e := (fields i.val i.isLt).1
      by_cases low : position A.K a i.val<8*A.c
      · rw [if_pos (show X.side i from low)]; simpa only [if_pos low,CornerPVM.field,X,chart,relabel,F',E'] using e
      · rw [if_neg (show ¬X.side i from low)]; simpa only [if_neg low,CornerPVM.field,X,chart,relabel,F',E'] using e
    · intro i; rw [←bit i.val i.isLt,X.read_digit]; have e := (fields i.val i.isLt).2
      by_cases low : position A.K a i.val<8*A.c
      · rw [if_pos (show X.side i from low)]; simpa only [if_pos low,CornerPVM.field,X,chart,relabel,F',E'] using e
      · rw [if_neg (show ¬X.side i from low)]; simpa only [if_neg low,CornerPVM.field,X,chart,relabel,F',E'] using e
  obtain ⟨F',E',tEq⟩ := target
  have scale' : G.trace G.m₀.root=mass := G.trace₀; have pm : 0<mass := by dsimp [mass]; positivity
  refine ⟨k,hk,U,top,G.m₀.root,G.m₀.hp,show 0<G.trace G.m₀.root from scale' ▸ pm,F',E',?_⟩
  change positiveScore _ srcH≤_/G.trace G.m₀.root; rw [scale']; apply (le_div_iff₀ pm).mpr
  change src.G.trace (src.G.pathPencil vu a' b' c')⁺≤G.trace (G.pathPencil vu a' b' c')⁺ at cmp
  rwa [sEq,tEq,mul_comm mass] at cmp
end SynchronousBinary.Six.Word.Atlas
