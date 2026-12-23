import SynchronousBinary.Six.Analysis.SixScaledLayout
import SynchronousBinary.Six.Clocks.SixClockGap

/-! The second limit transfers strict thresholds for the separated-length
layouts to the clock integral, without choosing a dimension in advance. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
noncomputable section
namespace SynchronousBinary.Six.Word
open Real Filter Finset Front MatrixAnalysis Path.BlockTrace Path.Sectors Path.Dispersion ClockIntegral Walls
open scoped Real Topology CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
variable {θ : ℝ} {a α u : I→ℝ} {b β v : J→ℝ}

private lemma marg_limit {I : Type} [Fintype I] (x : ℕ→I→ℝ) (c : I→ℝ) (w : ℕ→I→ℝ) (lim : ∀ i,Tendsto (fun n=>x n i) atTop (𝓝 (c i))) (bound : ∀ n i,|w n i|≤1) :
    Tendsto (fun n=>(∑ i,x n i*w n i)-(∑ i,c i*w n i)) atTop (𝓝 0) := by
  have h (i) : Tendsto (fun n=>(x n i-c i)*w n i) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr; have z := ((lim i).sub (tendsto_const_nhds (x:=c i))).abs; simp only [sub_self,abs_zero] at z
    apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) _ z
    filter_upwards with n; rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (bound n i)
  have s := tendsto_finsetSum univ (fun i _=>h i); simpa only [sum_const_zero,sub_mul,sum_sub_distrib] using s

namespace Scaled
variable (S : Scaled θ a α u b β v)
lemma score_limit (M : ℕ→PathLaw I J) (h0 : 0<θ) (hπ : θ<π/8) (ap : ∀ i,0<a i) (bp : ∀ j,0<b j) :
    Tendsto (fun n=>π*S.scale n*(S.layout n).discrete θ (M n)-clockScore (realPartTrace (M n).state.toLinearMap) (M n).F (M n).E a α u b β v) atTop (𝓝 0) := by
  have e := interaction_limit h0 (show θ<π/2 by linarith only [hπ,Real.pi_pos]) S.scale S.pos S.top S.l S.r a α b β ap bp S.llen S.lphase S.rlen S.rphase (fun n=>kernelTest (M n).test)
  have bound {K : Type} [Fintype K] (n) (G : Resolution K (M n).A) (i) : |((M n).state (G.proj i)).re|≤1 := ((M n).test.contract _).trans (IsStarProjection.norm_le _ (G.isProj i))
  let x := fun n i=>π*S.scale n*AuxLayout.excess θ ((S.layout n).lp i) ((S.layout n).lq i)
  let y := fun n j=>π*S.scale n*AuxLayout.excess θ ((S.layout n).rp j) ((S.layout n).rq j)
  have L := marg_limit x u (fun n i=>((M n).state ((M n).F.proj i)).re) S.lcoeff (fun n i=>bound n (M n).F i)
  have R := marg_limit y v (fun n j=>((M n).state ((M n).E.proj j)).re) S.rcoeff (fun n j=>bound n (M n).E j)
  have h := (e.add L).add R; simp only [zero_add] at h; apply h.congr; intro n
  dsimp only [clockScore,AuxLayout.discrete,AuxLayout.linear,x,y]; change (S.scale n*interaction θ (S.l n) (S.r n) (kernelTest (M n).test)-clockD (realPartTrace (M n).state.toLinearMap) (M n).F (M n).E a α b β+(_-_))+(_-_) = _
  have val (z : (M n).A) : (realPartTrace (M n).state.toLinearMap) z=((M n).state z).re := rfl
  simp only [val,mul_add,mul_sum,←mul_assoc]; rw [show π*S.scale n*(interaction θ (S.l n) (S.r n) (kernelTest (M n).test)/π)=S.scale n*interaction θ (S.l n) (S.r n) (kernelTest (M n).test) by field_simp]; ring
end Scaled

/-- A positive-length clock with no ties already obeys the full finite
matrix comparison if the six-question correlation sets coincide. -/
theorem separated_clock (eq : qa (Fin 6)=qc (Fin 6)) (a α u : I→ℝ) (b β v : J→ℝ) (ap : ∀ i,0<a i) (bp : ∀ j,0<b j) (ai : Function.Injective a) (bi : Function.Injective b)
    (B : FiniteModel) (F : Resolution I (Coeff B)) (E : Resolution J (Coeff B)) {k : ℝ} (win : k<clockScore (realPartTrace B.trace.toLinearMap) F E a α u b β v) :
    ∃ d : ℕ,0<d ∧ ∃ (L : Resolution I (CMatrix d)) (R : Resolution J (CMatrix d)),k<clockScore (mTrace d) L R a α u b β v := by
  obtain ⟨θ,h0,hπ,irr⟩ := clock_angle
  obtain ⟨S⟩ := scaled_layout h0 hπ irr a α u b β v ap bp ai bi
  let P := sourceLaw B F E; let s := clockScore (realPartTrace B.trace.toLinearMap) F E a α u b β v; let t := (k+s)/2
  have tlt : t<s := by dsimp only [t,s]; linarith only [win]
  have err := S.score_limit (fun _=>P) h0 hπ ap bp
  have lim : Tendsto (fun n=>π*S.scale n*(S.layout n).discrete θ P) atTop (𝓝 s) := by
    change Tendsto (fun n=>π*S.scale n*(S.layout n).discrete θ P-s) atTop (𝓝 0) at err
    simpa only [sub_add_cancel,zero_add] using err.add_const s
  obtain ⟨N,stay⟩ := eventually_atTop.mp (lim.eventually (lt_mem_nhds tlt))
  let z := fun n : ℕ=>n+N; have zt : Tendsto z atTop atTop := tendsto_add_atTop_nat N
  have pick (n) : ∃ d : ℕ,∃ pos : 0<d,∃ (L : Resolution I (CMatrix d)) (R : Resolution J (CMatrix d)),t<π*S.scale (z n)*(S.layout (z n)).discrete θ (finiteLaw d pos L R) := by
    let i := z n; have T0 := mul_pos Real.pi_pos (S.pos i); have source := stay i (by dsimp [i,z]; omega)
    obtain ⟨d,p,L,R,gt⟩ := AuxLayout.fixed_distance_comparison eq (S.codes i) (S.layout i) (S.lp i) (S.rp i) h0 hπ B F E (t/(π*S.scale i)) ((div_lt_iff₀ T0).mpr (by simpa only [mul_comm] using source))
    refine ⟨d,p,L,R,?_⟩; have h := (div_lt_iff₀ T0).mp gt; rwa [mul_comm] at h
  choose d pos L R gt using pick
  let Q (n) := finiteLaw (d n) (pos n) (L n) (R n)
  let M (i : ℕ) : PathLaw I J := Q (i-N)
  have err := (S.score_limit M h0 hπ ap bp).comp zt
  have gap : 0<t-k := by dsimp only [t,s]; linarith only [win]
  obtain ⟨n,hn⟩ := (err.eventually_lt_const gap).exists
  refine ⟨d n,pos n,L n,R n,?_⟩
  have id : M (z n)=Q n := by dsimp only [M,z]; rw [Nat.add_sub_cancel]
  change π*S.scale (z n)*(S.layout (z n)).discrete θ (M (z n))-clockScore _ _ _ a α u b β v<t-k at hn
  rw [id] at hn; change π*S.scale (z n)*(S.layout (z n)).discrete θ (Q n)-clockScore (realPartTrace (matrixState (d n)).toLinearMap) (L n) (R n) a α u b β v<t-k at hn
  rw [matrixState_real] at hn; linarith only [hn,gt n]

end SynchronousBinary.Six.Word
