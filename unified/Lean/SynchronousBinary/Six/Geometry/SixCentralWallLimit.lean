import SynchronousBinary.Six.Analysis.SixPhysicalWallMix

/-! Fixed-distance central interaction of the manuscript. The two outside
walls may recede at different rates. Both the finite positive-part score
and its limiting interaction refer to the PVMs of the *same* (possibly
varying) model at each index. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path.BlockTrace
open Real Filter Set Finset MeasureTheory LogTrace ClockIntegral Dispersion
open scoped Real Topology CStarAlgebra ComplexOrder Classical
variable {I J : Type} [Fintype I] [Fintype J] {l : I→ℕ} {r : J→ℕ}

private def oneWall {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] {T : K→Type} [∀ k,Fintype (T k)] {s : ∀ k,T k→ℤ} (W : Expanding T s) (k : K) :
    Expanding (fun _ : Unit=>T k) (singleOffset (s k)) where
  m := W.m
  pos := W.pos
  site n _ := W.site n k
  origin := W.origin
  coord n _ := W.coord n k
  disjoint i j t ne := False.elim (ne (Subsingleton.elim _ _))
  left _ := W.left k
  right _ := W.right k

def kernelTest (M : WallTest (Sides I J)) : Kernel.Model I J where
  A := M.A
  trace := M.trace.toLinearMap
  cont := M.trace.continuous
  norm_trace := M.contract
  F := M.labels false
  E := M.labels true
private def twoTest (M : WallTest (Sides I J)) : WallTest (Sides I J) := { M with labels := twins (M.labels false) (M.labels true) }
private def oneTest {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] {T : K→Type} [∀ k,Fintype (T k)] (M : WallTest T) (k : K) : WallTest (fun _ : Unit=>T k) := { M with labels := singleLabels (M.labels k) }

theorem central_wall_limit (W : Expanding (Sides I J) (offsets l r)) (lp : ∀ i,0<l i) (rp : ∀ j,0<r j) {θ : ℝ} (h0 : 0<θ) (hπ : θ<π/2) (M : ℕ→WallTest (Sides I J)) :
    Tendsto (fun n=>mixedScore (M n).trace ((M n).labels false) ((M n).labels true) (W.site n false) (W.site n true) θ-interaction θ l r (kernelTest (M n))/π) atTop (𝓝 0) := by
  let F := fun n=>(M n).labels false; let E := fun n=>(M n).labels true
  let a (n) := W.site n false; let b (n) := W.site n true
  let WL := oneWall W false; let WR := oneWall W true
  have id (n) : locations (a n) (b n)=W.site n := by funext k; cases k <;> rfl
  let Bf (n) := freeIntegrand (M n).trace (twins (F n) (E n)) (offsets l r) θ
  let Lf (n) := freeIntegrand (M n).trace (singleLabels (F n)) (singleOffset (fun i=> -(l i:ℤ))) θ
  let Rf (n) := freeIntegrand (M n).trace (singleLabels (E n)) (singleOffset (fun j=>(r j:ℤ))) θ
  let Bn (n) := finiteIntegrand (M n).trace (twins (F n) (E n)) (W.site n) θ
  let Ln (n) := finiteIntegrand (M n).trace (singleLabels (F n)) (oneLocation (a n)) θ
  let Rn (n) := finiteIntegrand (M n).trace (singleLabels (E n)) (oneLocation (b n)) θ
  have big := walls_to_free W h0 hπ (fun n=>twoTest (M n)); have left := walls_to_free WL h0 hπ (fun n=>oneTest (M n) false); have right := walls_to_free WR h0 hπ (fun n=>oneTest (M n) true)
  change Tendsto (fun n=>(∫ y in Ioi 0,Bn n y)-(∫ y in Ioi 0,Bf n y)) atTop (𝓝 0) at big
  change Tendsto (fun n=>(∫ y in Ioi 0,Ln n y)-(∫ y in Ioi 0,Lf n y)) atTop (𝓝 0) at left
  change Tendsto (fun n=>(∫ y in Ioi 0,Rn n y)-(∫ y in Ioi 0,Rf n y)) atTop (𝓝 0) at right
  have f (n) : (∫ y in Ioi 0,Bf n y)-(∫ y in Ioi 0,Lf n y)-(∫ y in Ioi 0,Rf n y)=interaction θ l r (kernelTest (M n)) := by
    have bi : IntegrableOn (Bf n) (Ioi 0) := (free_control W h0 hπ (twoTest (M n))).1
    have li : IntegrableOn (Lf n) (Ioi 0) := (free_control WL h0 hπ (oneTest (M n) false)).1
    have ri : IntegrableOn (Rf n) (Ioi 0) := (free_control WR h0 hπ (oneTest (M n) true)).1
    have ix : (∫ y in Ioi 0,((Bf n-Lf n)-Rf n) y)=(∫ y in Ioi 0,Bf n y)-(∫ y in Ioi 0,Lf n y)-(∫ y in Ioi 0,Rf n y) := by
      have e : (∫ y in Ioi 0,(Bf n-Lf n) y)=(∫ y in Ioi 0,Bf n y)-(∫ y in Ioi 0,Lf n y) := integral_sub bi li
      have e' : (∫ y in Ioi 0,((Bf n-Lf n)-Rf n) y)=(∫ y in Ioi 0,(Bf n-Lf n) y)-(∫ y in Ioi 0,Rf n y) := integral_sub (bi.sub li) ri
      exact e'.trans (congrArg (·-(∫ y in Ioi 0,Rf n y)) e)
    rw [←ix,interaction,←integral_neg]; apply setIntegral_congr_fun measurableSet_Ioi; intro y hy
    exact mixed_free (M n).trace (M n).cyc (M n).herm (F n) (E n) l r lp rp h0 hπ hy
  have e := ((big.sub left).sub right).div_const π; simp only [sub_zero,zero_div] at e; apply e.congr; intro n
  let _ : NeZero (W.m n) := ⟨(W.pos n).ne'⟩
  have eq := score_integrals (M n).trace (F n) (E n) (a n) (b n) (W.disjoint n false true Bool.false_ne_true) (M n).pos (M n).cyc (M n).herm (M n).normalized θ
  rw [id n] at eq; rw [←f n,eq]; change _=((∫ y in Ioi 0,Bn n y)-(∫ y in Ioi 0,Ln n y)-(∫ y in Ioi 0,Rn n y))/π-_; ring

end SynchronousBinary.Six.Path.BlockTrace
