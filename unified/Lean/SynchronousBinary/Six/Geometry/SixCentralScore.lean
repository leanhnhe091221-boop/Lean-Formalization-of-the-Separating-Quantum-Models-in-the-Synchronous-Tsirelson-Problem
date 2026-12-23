import SynchronousBinary.Six.Clocks.SixChannelScores

/-! Central positive-part score itself, not just its mixed finite difference.
Each one-sided compression is evaluated with its own PVM weights. The
sum of the marginal boundary charges is independent of the model. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path.Sectors
open Finset Real Filter Set MeasureTheory BlockTrace Walls LogTrace Dispersion ClockIntegral
open scoped Real Topology CStarAlgebra ComplexOrder Classical
variable {I J : Type} [Fintype I] [Fintype J]

structure PathLaw (I J : Type) [Fintype I] [Fintype J] where
  A : Type
  [cstar : CStarAlgebra A]
  [poset : PartialOrder A]
  [ordered : StarOrderedRing A]
  [nontrivial : Nontrivial A]
  state : A →ₚ[ℂ] ℂ
  normalized : state 1=1
  cyclic : ∀ a b,state (a*b)=state (b*a)
  F : Resolution I A
  E : Resolution J A
attribute [instance] PathLaw.cstar PathLaw.poset PathLaw.ordered PathLaw.nontrivial

def PathLaw.test (M : PathLaw I J) : WallTest (Sides I J) where
  A:=M.A
  trace:=⟨realPartTrace M.state.toLinearMap,Complex.continuous_re.comp (map_continuous M.state)⟩
  cyc:=fun a b=>congrArg Complex.re (M.cyclic a b)
  herm:=fun a=>by change (M.state (star a)).re=_; rw [map_star]; rfl
  normalized:=congrArg Complex.re M.normalized
  pos:=fun x y le=> (Complex.le_def.mp (M.state.monotone le)).1
  contract:=fun x=>(Complex.abs_re_le_norm _).trans ((TracialUltrapower.norm_trace_le_traceTwoNorm M.state M.normalized x).trans (TracialUltrapower.traceTwoNorm_le M.state M.normalized x))
  labels:=twins M.F M.E

private lemma weights {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (one : τ 1=1) (F : Resolution I A) :
    (∀ i,0≤(τ (F.proj i)).re) ∧ (∑ i,(τ (F.proj i)).re)=1 :=
  ⟨fun i=>(Complex.nonneg_iff.mp (τ.map_nonneg (F.isProj i).nonneg)).1,by rw [←Complex.re_sum,←map_sum,F.total,one,Complex.one_re]⟩

private lemma varying_mean (v : ℕ→I→ℝ) (p : ℕ→I→ℝ) (pos : ∀ n i,0≤p n i) (sum : ∀ n,∑ i,p n i=1) {c : ℝ} (lim : ∀ i,Tendsto (fun n=>v n i) atTop (𝓝 c)) :
    Tendsto (fun n=>∑ i,v n i*p n i) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr; intro ε ε0
  filter_upwards [eventually_all.mpr (fun i=>(Metric.tendsto_nhds.mp (lim i)) (ε/2) (half_pos ε0))] with n h
  have e : (∑ i,v n i*p n i)-c=∑ i,(v n i-c)*p n i := by simp only [sub_mul,sum_sub_distrib,←mul_sum,sum,mul_one]
  rw [Real.dist_eq,e]; calc _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,(ε/2)*p n i := sum_le_sum (fun i _=>by rw [abs_mul,abs_of_nonneg (pos n i)]; exact mul_le_mul_of_nonneg_right (h i).le (pos n i))
    _ < ε := by rw [←mul_sum,sum,mul_one]; linarith

lemma one_sided_limit {m : ℕ→ℕ} (t : ∀ n,I→Fin (m n)) (L : ∀ i,Tendsto (fun n=>(t n i).val+1) atTop atTop) (R : ∀ i,Tendsto (fun n=>m n-(t n i).val) atTop atTop)
    (M : ℕ→PathLaw I J) {θ : ℝ} (t0 : 0≤θ) (tπ : θ<π) :
    Tendsto (fun n=>arrayScore (realPartTrace (M n).state.toLinearMap) (entries (remove (block (delProj (singleLabels (M n).F) (oneLocation (t n)))) (free (M n).A (m n) θ)))-wall (m n+1) θ) atTop (𝓝 (-(1-cos θ))) := by
  let v := fun n i=>wall ((t n i).val+1) θ+wall (m n-(t n i).val) θ-wall (m n+1) θ
  let p := fun n i=>((M n).state ((M n).F.proj i)).re
  have w n := weights (M n).state (M n).normalized (M n).F
  have lim (i) : Tendsto (fun n=>v n i) atTop (𝓝 (-(1-cos θ))) := by
    have eq (n) : (t n i).val+1+(m n-(t n i).val)=m n+1 := by have z := (t n i).isLt; omega
    simpa only [v,eq] using single_deletion t0 tπ _ _ (L i) (R i)
  have h := varying_mean v p (fun n=>(w n).1) (fun n=>(w n).2) lim
  apply h.congr; intro n; rw [single_sided_score]; change (∑ i,(_-wall (m n+1) θ)*p n i)=_-wall (m n+1) θ
  simp only [sub_mul,sum_sub_distrib,←mul_sum,show ∑ i,p n i=1 from (w n).2,mul_one]; rfl

variable {l : I→ℕ} {r : J→ℕ}
/-- After subtracting the free interval score, both one-sided charges are
`−(1-cos θ)`. This fixes their sign relative to the auxiliary sectors. -/
theorem central_score (W : Expanding (Sides I J) (offsets l r)) (lp : ∀ i,0<l i) (rp : ∀ j,0<r j) {θ : ℝ} (t0 : 0<θ) (tπ : θ<π/2) (M : ℕ→PathLaw I J) :
    Tendsto (fun n=>let p := block (delProj (twins (M n).F (M n).E) (locations (W.site n false) (W.site n true))); let h := free (M n).A (W.m n) θ
      arrayScore (realPartTrace (M n).state.toLinearMap) (entries (remove p h))-wall (W.m n+1) θ-interaction θ l r (kernelTest (M n).test)/π) atTop (𝓝 (-2*(1-cos θ))) := by
  have ltπ : θ<π := by linarith only [tπ,Real.pi_pos]
  have mix := central_wall_limit W lp rp t0 tπ (fun n=>(M n).test)
  have L := one_sided_limit (fun n=>W.site n false) (W.left false) (W.right false) M t0.le ltπ
  let pair (n) : PathLaw J I := { M n with F:=(M n).E,E:=(M n).F }
  have R := one_sided_limit (fun n=>W.site n true) (W.left true) (W.right true) pair t0.le ltπ
  have h := (mix.add L).add R
  rw [show (0+ -(1-cos θ))+ -(1-cos θ)= -2*(1-cos θ) by ring] at h; apply h.congr; intro n
  let b := block (delProj (twins (M n).F (M n).E) (locations (W.site n false) (W.site n true)))
  let h := free (M n).A (W.m n) θ; let p := block (delProj (singleLabels (M n).F) (oneLocation (W.site n false))); let q := block (delProj (singleLabels (M n).E) (oneLocation (W.site n true))); let τ := realPartTrace (M n).state.toLinearMap
  let sc (z : Block (Fin (W.m n)) (M n).A) := arrayScore τ (entries z)
  change (sc (remove b h)-sc (remove p h)-sc (remove q h)+sc h-interaction θ l r _/π+(sc (remove p h)-wall _ θ))+(sc (remove q h)-wall _ θ)=sc (remove b h)-wall _ θ-interaction θ l r _/π
  have e : sc h=wall (W.m n+1) θ := full_free_score (M n).state (M n).normalized _ _
  rw [e]; ring

end SynchronousBinary.Six.Path.Sectors
