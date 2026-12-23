import SynchronousBinary.Six.Analysis.SixDecodedCorner

/-! The recovered path is a two-PVM path in **one** matrix-ultraproduct root
corner. The same geometry is used in the tested trace inequality, the clock
columns, the transition graph and the two operator-valued label readouts. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
noncomputable section
namespace SynchronousBinary.Six.Word.Atlas
open Flow Front MatrixAnalysis Filter Finset
open scoped ComplexOrder CStarAlgebra Classical
variable {m N : ℕ} {W : AlgebraicWord m N} {S T : Finset ℕ} (A : Atlas W S T)

/-- The row operators in the original coordinates, not abstract moments of a
new realization: the output digit PVM pair reproduces every compressed level
and digit and the tested score refers to this very same tuple. -/
def Matched {A₀ : FiniteModel} {M d : ℝ} (P : Prepared A₀ A.K W.gamma M⁻¹ d) (i₀ : S) (j₀ : T) (a : ℕ) (v u a' b' c' : ℝ) : Prop :=
  let I := Fin (A.K-1); let α := (Fintype.card (Site I):ℝ)⁻¹
  ∃ (B : FiniteModel) (φ : Matrix (Site I) (Site I) (Coeff A₀) →⋆ₐ[ℂ] Coeff B) (src : SourceClock φ P.π P.x P.bit W.gamma M⁻¹ d),
    (∀ z,(B.trace (φ z)).re=ampTrace A₀.trace z) ∧
    ∃ (k : ℕ → ℕ) (hk : ∀ n,0<k n) (U : Ultrafilter ℕ), (U : Filter ℕ)≤atTop ∧
    ∃ G : Geometry (matrixVonNeumannAlgebra k hk U) (matrixFinitePositiveTrace k hk U) W.gamma M⁻¹ d α,
      Rows.Observed src.G G ∧ Commute G.D G.S.B ∧
      (∃ (p : src.G.Phases (Fin A.K)) (q : G.Phases (Fin A.K)),∀ i,p.q i=src.G.orbit i.val ∧ q.q i=G.orbit i.val) ∧
      src.G.trace (src.G.pathPencil (v*u) a' b' c')⁺≤G.trace (G.pathPencil (v*u) a' b' c')⁺ ∧
      ∃ C : Chain _ A.K W.gamma M⁻¹,C.root=G.m₀.root ∧ (∀ n≤A.K,C.level n=G.atRoot n G.D) ∧ (∀ n<A.K,C.digit n=G.atRoot n G.S.B) ∧
        RootLabels C i₀ j₀ a A.c (A.start i₀ j₀) A.sched

theorem match_of_test {A₀ : FiniteModel} {a : ℕ} {M d v u a' b' c' : ℝ} (P : Prepared A₀ A.K W.gamma M⁻¹ d) (i₀ : S) (j₀ : T) (low : 8*A.u≤a) (ak : a≤A.K) (m1 : 1<M)
    (root : ∀ i j,backwards (A.word i j) W.gamma (A.start i₀ j₀) a=M) (cap : ∀ n≤A.K,backwards (A.word i₀ j₀) W.gamma (A.start i₀ j₀) n≤M)
    (read : MatrixReadout P v u a' b' c') : A.Matched P i₀ j₀ a v u a' b' c' := by
  obtain ⟨B,φ,src,pres,k,hk,U,hU,G,obs,db,phases,score⟩ := read
  have kp : 0<A.k := mul_pos W.redOrder_pos (pow_pos (by decide) _)
  have card : Fintype.card (Option (Fin (A.K-1)))=A.K := by rw [Fintype.card_option,Fintype.card_fin]; dsimp only [K]; omega
  rw [card] at phases; obtain ⟨p,q,ep⟩ := phases
  obtain ⟨C,e,level,bit⟩ := G.root_chain (matrixFiniteTrace_mul_comm k hk U) db q (fun i=>(ep i).2) (inv_ne_zero (zero_lt_one.trans m1).ne')
  exact ⟨B,φ,src,pres,k,hk,U,hU,G,obs,db,⟨p,q,ep⟩,score,C,e,level,bit,A.extract i₀ j₀ ak low m1 root cap C⟩

/-- All input normalizations/positions stay visible to the later path
calculation. In particular the positive normalization is a genuine maximum over
every label pair, independently of which labels have nonzero PVM mass. -/
def LabeledRealization (A₀ : FiniteModel) (F : Resolution S (Coeff A₀)) (E : Resolution T (Coeff A₀)) (i₀ : S) (j₀ : T) (δ : ℝ) : Prop :=
    ∃ (a : ℕ) (M d : ℝ), 0<a ∧ 8*A.u≤a ∧ a≤A.K ∧ 1<M ∧ 9/2≤(W.α-1)*M ∧ 0<d ∧ d<1 ∧ d≤δ ∧
    ∃ (g : Gluing S T W.gamma M) (P : Prepared A₀ A.K W.gamma M⁻¹ d),
      g.c=8*A.c ∧ (∀ i j n,g.Y i j n=backwards (A.word i j) W.gamma (A.start i₀ j₀) n) ∧ (∀ i j n,g.b i j n=if n∈A.word i j then 1 else 0) ∧
      (∀ i j,g.Y i j a=M) ∧ (∀ i j n,n≤A.K → 0<g.Y i j n ∧ g.Y i j n≤M) ∧
      (∀ o,level P.x o=g.X F E i₀ j₀ ((P.index o).val+1)) ∧ (∀ o,P.bit o=g.B F E i₀ j₀ (P.index o).val) ∧ (P.index none).val+1=a ∧
      ∀ v a' b' c' : ℝ,0<v → v<1 → v≠1/2 → A.Matched P i₀ j₀ a v (-(v*(1-v))*W.gamma⁻¹/d) a' b' c'

lemma lift_test {A₀ : FiniteModel} {F : Resolution S (Coeff A₀)} {E : Resolution T (Coeff A₀)} {i₀ : S} {j₀ : T} {δ : ℝ}
    (test : W.Realized F E i₀ j₀ A.R A.L A.mask A.c A.u A.H A.roundIndex δ) : A.LabeledRealization A₀ F E i₀ j₀ δ := by
  obtain ⟨a,M,d,ap,lo,ak,m1,scale,d0,d1,δd,g,P,seam,eq,bits,root,cap,id,dig,idx,test⟩ := test
  have hit (i j) : backwards (A.word i j) W.gamma (A.start i₀ j₀) a=M := (eq i j a).symm.trans (root i j)
  have upper (n) (le : n≤A.K) : backwards (A.word i₀ j₀) W.gamma (A.start i₀ j₀) n≤M := (eq i₀ j₀ n) ▸ (cap i₀ j₀ n le).2
  exact ⟨a,M,d,ap,lo,ak,m1,scale,d0,d1,δd,g,P,seam,eq,bits,root,cap,id,dig,idx,fun v b c e h z ne=>A.match_of_test P i₀ j₀ lo ak m1 hit upper (test v b c e h z ne)⟩
end SynchronousBinary.Six.Word.Atlas
namespace SynchronousBinary.Six.Word
open Front Finset
open scoped Classical CStarAlgebra

/-- Under equality at six, *any* source PVM pair on these two label sets is
compared to the actual pair encoded by the matrix competitor. Both sets of
four marked sites and the ordinary/reversed layout are retained. -/
theorem two_pvm_corner_comparison (eq : qa (Fin 6)=qc (Fin 6)) (S T : Finset ℕ) (J P m N : ℕ) (i₀ : S) (j₀ : T)
    (js : ∀ i∈S,i≤J) (jt : ∀ j∈T,j≤P) (hm : 2≤m) (room : max J P<m^120) (size : 2*max S.card T.card+2≤m) :
    ∃ W : AlgebraicWord m (max N ((32*m^120)^2)),∀ (gap : ℕ) (holes : Finset ℕ), (∃ z : ℕ,∀ v∈holes,z ≤ v ∧ v ≤ z+W.n) →
    let D := 2*W.n; let c := D+P+1; let axis := D+J+c+gap; let u := axis+D+5; let H := W.n/2+1
    holes⊆range u → ∀ bound : ℕ,∃ A : Atlas W S T,bound<A.k ∧ A.J=J ∧ A.P=P ∧ A.axis=axis ∧ A.u=u ∧ A.H=H ∧ A.c=c ∧ A.holes=holes ∧
      ∀ (B : FiniteModel) (F : Resolution S (Coeff B)) (E : Resolution T (Coeff B)) (δ : ℝ),0<δ → A.LabeledRealization B F E i₀ j₀ δ := by
  obtain ⟨W,tests⟩ := two_pvm_clock_test eq S T J P m N i₀ j₀ js jt hm room size
  refine ⟨W,?_⟩; intro gap holes short; dsimp only; intro early bound
  let D := 2*W.n; let h := m^120; let c := D+P+1; let axis := D+J+c+gap; let u := axis+D+5; let H := W.n/2+1
  obtain ⟨n,big,_,_,matrix⟩ := tests gap holes short (max bound (u+H))
  have LL := W.layout hm (show S.Nonempty from ⟨_,i₀.property⟩) js ((le_max_left ..).trans_lt room)
  have RR := W.layout hm (show T.Nonempty from ⟨_,j₀.property⟩) jt ((le_max_right ..).trans_lt room)
  have db : (32*h)^2≤W.n := ((le_max_right N ((32*h)^2)).trans (le_max_left ..)).trans W.degree_large.le
  have pos := LL.pos; have deg := LL.large
  let A : Atlas W S T := ⟨J,P,c,axis,u,H,n,holes,hm,db,LL,RR,by omega,by omega,by dsimp only [D,c]; omega,
    by dsimp only [axis,D]; omega,by dsimp only [u]; omega,by dsimp only [H]; omega,by dsimp only [H]; omega,(le_max_right bound (u+H)).trans big.le,short,early⟩
  refine ⟨A,(le_max_left ..).trans_lt big,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro B F E δ δ0; exact A.lift_test (matrix B F E δ δ0)
end SynchronousBinary.Six.Word
