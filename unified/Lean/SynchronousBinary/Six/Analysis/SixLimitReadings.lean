import SynchronousBinary.Six.Analysis.SixLimitGeometry

/-! The bounded corner resolvents, the fixed-edge square roots, the cubic test
and the Woodbury penalty survive flattening. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
noncomputable section
namespace SynchronousBinary.Six.Front.DoubleLimit
open MatrixAnalysis Filter
open scoped Topology CStarAlgebra ComplexOrder
variable {γ r d α : ℝ} {C : ℕ → MatrixClock γ r d α}

private lemma inverse_related {p x g : ∀ i,Fib C i} {P X Y : Target C} (ep : Related C p P) (ex : Related C x X)
    (ic : ∀ i,CornerInverse (p i) (x i) (g i) d) (ix : CornerInverse P X Y d) : Related C g Y := by
  obtain ⟨y,hy⟩ := Related.bounded (C := C) g (fun i=>(ic i).bound)
  have yp := (hy.mul ep).eq hy (fun i=>(ic i).supported.2); have left := (hy.mul ex).eq ep (fun i=>(ic i).inverse.2)
  exact cornerInverse_unique yp ix.supported.1 left ix.inverse.1 ▸ hy

private def clipEdge (d s : ℝ) := Real.sqrt ((1-s^2)*(1-(d/max d s)^2))
private lemma clip_cont (d0 : 0<d) : Continuous (clipEdge d) := by
  unfold clipEdge; fun_prop (disch := exact fun s => (d0.trans_le (le_max_left d s)).ne')
private lemma fill_edge {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {E D : A} (ep : IsStarProjection E)
    (dp : 0≤D) (dl : d • E≤D) (d1 : d≤1) : edge d (D+(1-E))=cfc (clipEdge d) (D+(1-E)) := by
  have s := (dp.isSelfAdjoint.add ep.one_sub.isSelfAdjoint)
  have lo : algebraMap ℝ A d≤D+(1-E) := by
    rw [Algebra.algebraMap_eq_smul_one]; calc d • (1:A)=d • E+d • (1-E) := by rw [←smul_add,add_sub_cancel]
                                          _ ≤ _ := add_le_add dl (by simpa only [one_smul] using smul_le_smul_of_nonneg_right d1 ep.one_sub.nonneg)
  apply cfc_congr; intro t ht; rw [clipEdge,max_eq_right ((algebraMap_le_iff_le_spectrum s).mp lo t ht)]

namespace LimitGeometry
variable (L : LimitGeometry C)
lemma di (d0 : 0<d) (d1 : d≤1) : Related C (fun i=>(C i).G.di) L.G.di := inverse_related L.e L.base (fun i=>(C i).G.dInv d0 d1) (L.G.dInv d0 d1)
lemma xi (d0 : 0<d) (d1 : d≤1) : Related C (fun i=>(C i).G.xi) L.G.xi := inverse_related L.e L.next (fun i=>(C i).G.xInv d0 d1) (L.G.xInv d0 d1)
lemma yi (d0 : 0<d) (d1 : d≤1) : Related C (fun i=>(C i).G.yi) L.G.yi := inverse_related L.f L.vert (fun i=>(C i).G.yInv d0 d1) (L.G.yInv d0 d1)
lemma xk (d0 : 0<d) (d1 : d≤1) (r0 : 0≤r) : Related C (fun i=>(C i).G.xk) L.G.xk := inverse_related L.e (L.next.add (L.e.smul r)) (fun i=>(C i).G.xShiftInv d0 d1 r0) (L.G.xShiftInv d0 d1 r0)
lemma yk (d0 : 0<d) (d1 : d≤1) (r0 : 0≤r) : Related C (fun i=>(C i).G.yk) L.G.yk := inverse_related L.f (L.vert.add (L.f.smul r)) (fun i=>(C i).G.yShiftInv d0 d1 r0) (L.G.yShiftInv d0 d1 r0)
lemma P : Related C (fun i=>(C i).G.S.P) L.G.S.P := L.e.sub L.b
lemma W (d0 : 0<d) (d1 : d≤1) : Related C (fun i=>(C i).G.W₀) L.G.W₀ ∧ Related C (fun i=>(C i).G.W) L.G.W := by
  let z := L.base.add (Related.one.sub L.e)
  have sa (i : ℕ) := (C i).G.dp.isSelfAdjoint.add (C i).G.S.eP.one_sub.isSelfAdjoint
  have hj := z.cfc' (clipEdge d) (clip_cont d0) sa
  have ci (i : ℕ) := fill_edge (C i).G.S.eP (C i).G.dp (C i).G.dl d1
  have ei := fill_edge L.G.S.eP L.G.dp L.G.dl d1
  simp only [←ci,←ei] at hj
  exact ⟨L.m₀.mul hj,L.m₁.mul ((L.e.sub L.next.sq).sqrt (fun i=>edge_square_nonneg (C i).G.S.eP (C i).G.xr.left (C i).G.xp (C i).G.xu))⟩

lemma penalty_tendsto (d0 : 0<d) (d1 : d≤1) (r0 : 0≤r) : Tendsto (fun i=>(C i).G.penalty) (U : Filter ℕ) (𝓝 L.G.penalty) :=
  (L.b.mul (((L.di d0 d1).smul γ⁻¹).sub (L.xk d0 d1 r0))).realTrace

lemma cubic_tendsto (d0 : 0<d) (d1 : d≤1) (r0 : 0≤r) (v u κ a b : ℝ) :
    Tendsto (fun i=>(C i).G.cubicScore v u κ a b) (U : Filter ℕ) (𝓝 (L.G.cubicScore v u κ a b)) := by
  let G (i : ℕ) := (C i).G; let c (i : ℕ) := (G i).coeff v u κ a b; let cf := L.G.coeff v u κ a b
  have hn : Related C (fun i=>(c i).N) cf.N := ((((L.e.smul a).add (L.base.smul b)).sub (L.next.smul (2*v*κ))).add ((L.xi d0 d1).smul κ))
  have hv : Related C (fun i=>(c i).V) cf.V := (L.f.smul a).sub ((L.yi d0 d1).smul κ)
  obtain ⟨w₀,w⟩ := L.W d0 d1
  have hL : Related C (fun i=>(c i).L) cf.L := w.smul v
  have hZ : Related C (fun i=>(c i).Z) cf.Z := (w₀.smul u).add (w.smul κ)
  have gr {f : ∀ i,Fib C i} {x : Target C} (h : Related C f x) : Related C (fun i=>gram₁ (f i) (c i).L (c i).Z) (gram₁ x cf.L cf.Z) :=
    (((hL.star'.mul h).mul hZ).add ((hZ.star'.mul h).mul hL))
  have gy := gr (L.yi d0 d1); have gk := gr (L.yk d0 d1 r0)
  have hk : Related C (fun i=>K₃ (G i).S (G i).yi (c i)) (K₃ L.G.S L.G.yi cf) := (L.P.mul (hn.sub gy)).mul L.P
  exact (hv.realTrace.add (((L.P.mul gy).add (L.b.mul gk)).realTrace)).add ((hk.posPart (fun i=>(G i).cubic_sa d0 d1 v u κ a b)).realTrace)

lemma observed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {M : VonNeumannAlgebra V} {τ : M.toStarSubalgebra →ₚ[ℂ] ℂ}
    (A : Geometry M τ γ r d α) (d0 : 0<d) (d1 : d≤1) (obs : ∀ i,Rows.Observed A (C i).G) : Rows.Observed A L.G :=
  ⟨(L.vert.trace_const (fun i=>(obs i).y.symm)).symm,(L.next.trace_const (fun i=>(obs i).x.symm)).symm,(L.b.trace_const (fun i=>(obs i).digit.symm)).symm,
   ((L.b.mul (L.di d0 d1)).trace_const (fun i=>(obs i).di.symm)).symm,((L.b.mul (L.xi d0 d1)).trace_const (fun i=>(obs i).xi.symm)).symm⟩
end LimitGeometry
end SynchronousBinary.Six.Front.DoubleLimit
