import SynchronousBinary.Tsirelson.ThresholdIndex
import SynchronousBinary.Tsirelson.AppendixAArrays

/-! §9.1. Prescribe the eight gap derivatives on an actual inverse chart.
The remaining gaps have finite but otherwise unrestricted derivatives. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA
open Filter Topology _root_.SynchronousBinary.Tsirelson.Word Threshold.Physical
open scoped Classical Matrix
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {n : ℕ} {r : GapVector → Rigid.Site n → ℝ} {f : Option (Fin 8) → Rigid.Site n}
    {M R : GapVector → GapArray} {x y : GapVector}

abbrev Labels {n : ℕ} (f : Option (Fin 8) → Rigid.Site n) := Fin 8 ⊕ Unused f

def motionLine (y : GapVector) (g : Labels f → ℝ) (t : ℝ) : GapVector :=
  y + t • (fun i => g (.inl i) / 2)

@[simp] lemma motion_zero (g : Labels f → ℝ) : motionLine y g 0 = y := by
  simp [motionLine]

lemma motion_continuous (g : Labels f → ℝ) : Continuous (motionLine y g) := by
  unfold motionLine; fun_prop

variable (A : InverseChart r f M R x)
lemma motion_near (hy : y ∈ A.chart.U) (g : Labels f → ℝ) :
    Tendsto (fun t => A.params (motionLine y g t)) (𝓝 0) (𝓝 (A.params y)) :=
  (A.analytic y hy).continuousAt.tendsto.comp (by
    simpa only [motion_zero] using (motion_continuous (y:=y) g).tendsto 0)

lemma motion_prices (hy : y ∈ A.chart.U) (g : Labels f → ℝ) :
    ∃ p : Labels f → ℝ, (∀ i ∈ Set.range (pick (Unused f)), p i = g i) ∧
      ∀ i, Tendsto (fun t : ℝ => 2*(t⁻¹ * (costs A.chart (motionLine y g t) i -
        costs A.chart y i))) (𝓝[>] 0) (𝓝 (p i)) := by
  let C := fun i t => costs A.chart (motionLine y g t) i
  have hd (i) : DifferentiableAt ℝ (C i) 0 := by
    have hl : DifferentiableAt ℝ (motionLine y g) 0 := by unfold motionLine; fun_prop
    rcases i with a|a
    · exact differentiableAt_pi.mp hl a
    · have hh : DifferentiableAt ℝ (r ∘ A.params) y :=
        (A.analyticRoots y hy).differentiableAt.comp y (A.analytic y hy).differentiableAt
      have hr : DifferentiableAt ℝ (fun t => r (A.params (motionLine y g t))) 0 :=
        (show DifferentiableAt ℝ (r ∘ A.params) (motionLine y g 0) from by rw [motion_zero]; exact hh).comp 0 hl
      unfold C costs
      rw [A.unused_eq]
      exact ((differentiableAt_apply _ _).comp 0 hr).sub
        ((differentiableAt_apply _ _).comp 0 hr)
  refine ⟨fun i => 2 * deriv (C i) 0,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    have he : HasDerivAt (C (.inl i)) (g (.inl i)/2) 0 := by
      simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const (g (.inl i)/2)).const_add (y i))
    change 2 * deriv (C (.inl i)) 0 = g (.inl i)
    rw [he.deriv]
    ring
  · intro i
    simpa only [C,zero_add,smul_eq_mul,motion_zero] using
      ((hd i).hasDerivAt.tendsto_slope_zero_right.const_mul 2)

lemma motion_choice (hy : y ∈ A.chart.U) (g : Labels f → ℝ) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝[>] 0) ∧
      ∀ k, 0 < t k ∧ motionLine y g (t k) ∈ A.chart.U := by
  obtain ⟨t,ht⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  have hb : ∀ᶠ u in 𝓝[>] (0:ℝ), motionLine y g u ∈ A.chart.U :=
    ((motion_continuous (y:=y) g).continuousWithinAt (x:=0) (s:=Set.Ioi 0)).eventually
      (A.chart.isOpen.eventually_mem (by simpa using hy))
  have hp : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (hp.and hb))
  have hl : Tendsto (fun k : ℕ => k+N) atTop atTop := tendsto_add_atTop_nat N
  exact ⟨fun k => t (k+N),ht.comp hl,fun k => hN _ (Nat.le_add_left _ _)⟩

theorem matches_unique {p q : Rigid.Weights n} {z : P} (hp : Matches p z) (hq : Matches q z) :
    p = q := by
  have hu := hp.u.trans hq.u.symm
  have hv := hp.v.trans hq.v.symm
  have hw := hp.w.trans hq.w.symm
  have hz := hp.z.trans hq.z.symm
  have hb := hp.balance.symm.trans hq.balance
  have hs := hp.sign.trans hq.sign.symm
  cases p; cases q
  simp_all only

end SynchronousBinary.Tsirelson.AppendixA
