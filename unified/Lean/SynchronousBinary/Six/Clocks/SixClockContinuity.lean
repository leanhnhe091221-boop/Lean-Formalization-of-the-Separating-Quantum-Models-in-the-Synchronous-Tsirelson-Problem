import SynchronousBinary.Six.Clocks.SixClockComparison

/-! Removing tied length parameters. Finitely many lengths can be nudged
upward to distinct values. Continuity of the integrated trace-power score
is uniform in the C*-algebra, trace and PVMs, not just at the source. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
noncomputable section
namespace SynchronousBinary.Six.Word
open Real Filter Finset Set Front MatrixAnalysis Path.BlockTrace Path.Sectors Path.Dispersion ClockIntegral
open scoped Real Topology CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

private lemma select_fin (n : ℕ) (s : Fin n→Set ℝ) (inf : ∀ i,(s i).Infinite) : ∃ f : Fin n→ℝ,Function.Injective f ∧ ∀ i,f i∈s i := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨f,fi,fs⟩ := ih (fun i=>s i.succ) (fun i=>inf i.succ)
    obtain ⟨v,hv,new⟩ := (inf 0).exists_notMem_finset (univ.image f)
    have ne (i : Fin n) : v≠f i := fun eq=>new (mem_image.mpr ⟨i,mem_univ i,eq.symm⟩)
    refine ⟨Fin.cons v f,?_,Fin.cases (by simpa only [Fin.cons_zero] using hv) (fun i=>by simpa only [Fin.cons_succ] using fs i)⟩
    intro i j; refine Fin.cases ?_ (fun b=>?_) i <;> refine Fin.cases ?_ (fun c=>?_) j
    · exact fun _=>rfl
    · exact fun h=>(ne c h).elim
    · exact fun h=>(ne b h.symm).elim
    · exact fun h=>congrArg Fin.succ (fi h)

lemma distinct_approximants {K : Type} [Fintype K] (a : K→ℝ) : ∃ f : ℕ→K→ℝ,(∀ n,Function.Injective (f n)) ∧ (∀ n i,a i≤f n i) ∧ ∀ i,Tendsto (fun n=>f n i) atTop (𝓝 (a i)) := by
  let e := Fintype.equivFin K; let δ := fun n : ℕ=>1/((n:ℝ)+1)
  have small (n) : 0<δ n := by dsimp [δ]; positivity
  have pick (n) : ∃ f : K→ℝ,Function.Injective f ∧ ∀ i,f i∈Ioo (a i) (a i+δ n) := by
    obtain ⟨g,gi,bound⟩ := select_fin (Fintype.card K) (fun k=>Ioo (a (e.symm k)) (a (e.symm k)+δ n)) (fun k=>Ioo_infinite (lt_add_of_pos_right _ (small n)))
    exact ⟨g ∘ e,gi.comp e.injective,fun i=>by simpa only [e.symm_apply_apply,Function.comp_apply] using bound (e i)⟩
  choose f fi fr using pick
  refine ⟨f,fi,fun n i=>(fr n i).1.le,?_⟩; intro i
  have z : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have upper := z.const_add (a i); rw [add_zero] at upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper (Eventually.of_forall (fun n=>(fr n i).1.le)) (Eventually.of_forall (fun n=>(fr n i).2.le))

omit [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] in
private lemma controlled_target {η : ℝ} (ep : 0<η) (a x : I→ℝ) (b y : J→ℝ) (ha : ∀ i,η≤a i) (hb : ∀ j,η≤b j) : (target a x b y).Controlled η 1 := by
  intro s s0
  have bd (t v : ℝ) (ht : η≤t) : ‖ideal t v s‖≤exp (-η*s) := by
    rw [ideal,Complex.norm_exp]; simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) s0)
  exact ⟨fun i=>bd _ _ (ha i),fun j=>bd _ _ (hb j),by simpa only [target,abs_one,one_mul] using Real.one_le_exp (mul_nonneg ep.le s0)⟩

private lemma target_series (M : Kernel.Model I J) {η : ℝ} (ep : 0<η) (a x : I→ℝ) (b y : J→ℝ) (ha : ∀ i,η≤a i) (hb : ∀ j,η≤b j) : (target a x b y).series M=clockD M.trace M.F M.E a x b y := by
  rw [clockD_eq_series M.trace M.cont M.norm_trace _ _ _ _ _ _ ha hb (add_pos ep ep)]
  simp [Kernel.series,Kernel.mode,target,ideal,Kernel.round,roundTrip,endField,term]

theorem uniform_length_limit (a x u : I→ℝ) (b y v : J→ℝ) (ap : ∀ i,0<a i) (bp : ∀ j,0<b j)
    (f : ℕ→I→ℝ) (g : ℕ→J→ℝ) (fa : ∀ n i,a i≤f n i) (gb : ∀ n j,b j≤g n j) (fl : ∀ i,Tendsto (fun n=>f n i) atTop (𝓝 (a i))) (gl : ∀ j,Tendsto (fun n=>g n j) atTop (𝓝 (b j)))
    (P : ℕ→PathLaw I J) : Tendsto (fun n=>let τ := realPartTrace (P n).state.toLinearMap; clockScore τ (P n).F (P n).E (f n) x u (g n) y v-clockScore τ (P n).F (P n).E a x u b y v) atTop (𝓝 0) := by
  obtain ⟨i,_,al⟩ := exists_min_image univ a univ_nonempty; obtain ⟨j,_,bl⟩ := exists_min_image univ b univ_nonempty
  let η := min (a i) (b j); have ep : 0<η := lt_min (ap _) (bp _)
  have aη (k) : η≤a k := (min_le_left ..).trans (al k (mem_univ _)); have bη (k) : η≤b k := (min_le_right ..).trans (bl k (mem_univ _))
  let X := fun n=>target (f n) x (g n) y; let Y := target a x b y; let M := fun n=>kernelTest (P n).test
  have cv : Kernel.Converges X Y := by
    intro s sp; have cont (v : ℝ) : Continuous (fun t=>ideal t v s) := by dsimp [ideal]; fun_prop
    exact ⟨tendsto_pi_nhds.mpr (fun k=>(cont (x k)).continuousAt.tendsto.comp (fl k)),tendsto_pi_nhds.mpr (fun k=>(cont (y k)).continuousAt.tendsto.comp (gl k)),tendsto_const_nhds⟩
  have h := Kernel.uniform_series X Y M ep (Eventually.of_forall (fun n=>controlled_target ep _ _ _ _ (fun k=>(aη k).trans (fa n k)) (fun k=>(bη k).trans (gb n k)))) (controlled_target ep _ _ _ _ aη bη) cv
  apply h.congr; intro n; rw [show (X n).series (M n)=_ from target_series (M n) ep _ _ _ _ (fun k=>(aη k).trans (fa n k)) (fun k=>(bη k).trans (gb n k)),show Y.series (M n)=_ from target_series (M n) ep _ _ _ _ aη bη]
  dsimp only [clockScore]; abel

end SynchronousBinary.Six.Word
