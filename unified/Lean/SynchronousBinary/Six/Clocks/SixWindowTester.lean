import SynchronousBinary.Six.Analysis.SixThreeWindows

/-! One honest period carries *all* named intervals before the comparison
with finite matrices; the cut, the scalar normalization and the bias are
quantified once for all angles on that chosen period. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
noncomputable section
namespace SynchronousBinary.Six.Word.AuxLayout
open Finset Real Front SynchronousBinary.Six.Path MatrixAnalysis
open scoped CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] {l : I→ℕ} {r : J→ℕ}

structure Realized {m N : ℕ} {W : AlgebraicWord m N} (C : Codes l r) (U : AuxLayout l r) (A : Atlas W C.S C.T) (i₀ : C.S) (j₀ : C.T) (B : FiniteModel) (F : Resolution C.S (Coeff B)) (E : Resolution C.T (Coeff B)) (δ : ℝ) where
  a : ℕ
  M : ℝ
  d : ℝ
  ak : a≤A.K
  mp : 0<M
  bounds : A.Bounds i₀ j₀ M
  scale : 9/2≤(W.α-1)*M
  root : ∀ i j,A.Y i₀ j₀ i j a=M
  d0 : 0<d
  small : d≤δ
  plan : A.WindowPlan a (C.origin A.D)
  windows : plan.windows=U.windows m (m^120) (by have h := A.hm; omega)
  test : ∀ θ β : ℝ,let sites := A.actualSite i₀ j₀ F E ak mp bounds; β<arrayScore (realPartTrace B.trace.toLinearMap) (weighted sites d θ) →
    ∃ rank : ℕ,0<rank ∧ ∃ (F' : Resolution C.S (CMatrix rank)) (E' : Resolution C.T (CMatrix rank)),β<arrayScore (mTrace rank) (weighted (A.actualSite i₀ j₀ F' E' ak mp bounds) d θ)

/-- No free geometry or mask assumptions on the period chosen by equality.
The layout is fixed before the atlas, and the comparison is uniform in the
threshold for the actual finite chart. -/
theorem window_tester (eq : qa (Fin 6)=qc (Fin 6)) (U : AuxLayout l r) (C : Codes l r) (i₀ : C.S) (j₀ : C.T) {m : ℕ} (hm : 2≤m) (fit : U.Fits C m)
    (size : 2*max C.S.card C.T.card+2≤m) (N period : ℕ) : ∃ W : AlgebraicWord m (max N ((32*m^120)^2)),∃ A : Atlas W C.S C.T,
    period<A.k ∧ A.J=C.leftMax ∧ A.P=C.rightMax ∧ A.c=C.cut A.D ∧ A.axis=C.axis A.D ∧ A.Bands (2*m) ∧
     ∀ (B : FiniteModel) (F : Resolution C.S (Coeff B)) (E : Resolution C.T (Coeff B)) (δ : ℝ),0<δ → Nonempty (Realized C U A i₀ j₀ B F E δ) := by
  let h := m^120; have mpos : 0<m := by omega
  have bigH : 8*m≤h := by
    have b := Nat.pow_le_pow_left hm 3; have e : m^3≤m^119 := Nat.pow_le_pow_right mpos (by decide)
    change 8*m≤m^120; rw [show m^120=m^119*m from pow_succ ..]; apply Nat.mul_le_mul_right; omega
  have levels := fit.codes
  have room : max C.leftMax C.rightMax<m^120 := by dsimp only [h] at bigH; omega
  obtain ⟨W,pick⟩ := finite_path_comparison eq C.S C.T C.leftMax C.rightMax m N i₀ j₀ C.js C.jt hm room size
  let D := 2*W.n; let o := C.origin D; let ws := U.windows m h mpos; let holes := holesFor D h (2*m) o ws
  have large : 800*h<D := by dsimp [D,h]; have q := (le_max_right (max N ((32*m^120)^2)) (10*(40*m^120))).trans_lt W.degree_large; omega
  obtain ⟨geometry,early,apart,len⟩ := U.possible (D:=D) hm large bigH fit
  obtain ⟨short,sub⟩ := short_holes W (2*m) o ws geometry (by omega : 2*m≤m^120)
  let axe := C.axis D; let u := axe+D+5
  have beyond : D+170*h<u := by dsimp [u,axe,Codes.axis,Codes.cut,Codes.gap]; omega
  have inside : holes⊆range u := sub u (by omega)
  obtain ⟨A,per,j,p,axis,u',H,c,mask,model⟩ := pick C.gap holes short inside period
  have dd : A.D=D := rfl; have ax : A.axis=axe := axis; have uu : A.u=u := u'; have cc : A.c=C.cut D := c
  have bands : A.Bands (2*m) := ⟨by omega,by omega,by rw [ax,dd]; dsimp [axe,Codes.axis,Codes.cut,Codes.gap]; omega,by rw [dd,uu]; exact beyond,by intro v hv; rw [mask] at hv; exact geometry v (mem_filter.mp hv).2⟩
  refine ⟨W,A,per,j,p,cc,ax,bands,?_⟩; intro B F E δ δ0
  obtain ⟨a,M,d,ak,mp,bounds,ap,cut,m1,scale,dp,d1,dδ,root,cmp⟩ := model B F E δ δ0
  have per' : A.u+A.H≤A.k := A.period
  have masks : A.holes=Atlas.omitWindows A.k o ws := by
    rw [mask]; ext v; simp only [holes,holesFor,Atlas.omitWindows,mem_filter,mem_range]; constructor
    · rintro ⟨cap,s⟩; exact ⟨by change v<D+160*h+2*m+1 at cap; omega,s⟩
    · rintro ⟨h,s⟩; have e := geometry v s; dsimp only [Clustered] at e; exact ⟨by rcases e with e|e|e <;> omega,s⟩
  let plan : A.WindowPlan a o := ⟨ws,C.origin_mod D,masks,fun w hw=>by have e := early w hw; change 8*A.u≤a at cut; rw [uu] at cut; change _ ∧ (o:ℤ)-w.left<a; exact ⟨e.1,lt_of_lt_of_le e.2 (by exact_mod_cast cut)⟩,apart,len⟩
  exact ⟨⟨a,M,d,ak,mp,bounds,scale,root,dp,dδ,plan,rfl,fun θ=>A.weighted_comparison i₀ j₀ B F E ak mp bounds dp cmp θ⟩⟩

end SynchronousBinary.Six.Word.AuxLayout
