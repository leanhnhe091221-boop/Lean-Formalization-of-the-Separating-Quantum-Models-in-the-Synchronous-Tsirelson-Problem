import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Analytic.Constructions

/-! Uniform local derivative estimates and their restriction by linear
contractions. These estimates apply to analytic sections on product algebras. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow
open Filter Topology
variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- On one common neighborhood, every component and every derivative of
order at most `k` is bounded by a single constant. -/
theorem analytic_bounds {ι : Type*} [Finite ι] (f : ι → E → F)
    (hf : ∀ i, AnalyticAt ℝ (f i) 0) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in 𝓝 (0:E), ∀ i, AnalyticAt ℝ (f i) x ∧
      ∀ n : ℕ, n ≤ k → ‖iteratedFDeriv ℝ n (f i) x‖ ≤ K := by
  let B := fun p : ι × Fin (k+1) => ‖iteratedFDeriv ℝ p.2.1 (f p.1) 0‖
  obtain ⟨C,hC⟩ := (Set.finite_range B).bddAbove
  have hK : 0 < max C 0 + 1 := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  refine ⟨_, hK, eventually_all.mpr fun i => ?_⟩
  have h : ∀ᶠ x in 𝓝 (0:E), ∀ m : Fin (k+1),
      ‖iteratedFDeriv ℝ m.1 (f i) x‖ < max C 0 + 1 := by
    refine eventually_all.mpr fun m => ?_
    have hc : ContinuousAt (iteratedFDeriv ℝ m.1 (f i)) 0 :=
      ((hf i).contDiffAt : ContDiffAt ℝ m.1 (f i) 0).continuousAt_iteratedFDeriv le_rfl
    apply hc.norm.eventually_lt continuousAt_const
    exact lt_of_le_of_lt ((hC (Set.mem_range_self (f := B) (i,m))).trans (le_max_left _ _))
      (lt_add_one _)
  filter_upwards [(hf i).eventually_analyticAt, h] with x ha hb
  exact ⟨ha, fun n hn => (hb ⟨n, Nat.lt_succ_of_le hn⟩).le⟩

/-- Taking one coordinate of a function on a product, with the argument
supported in that coordinate, cannot increase any derivative norm. -/
theorem restriction_bound (L : G →L[ℝ] E) (R : F →L[ℝ] H)
    (hL : ‖L‖ ≤ 1) (hR : ‖R‖ ≤ 1) {f : E → F} {x : G}
    (h : AnalyticAt ℝ f (L x)) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (R ∘ f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ := by
  have h' : ContDiffAt ℝ n (f ∘ L) x := (h.comp (L.analyticAt x)).contDiffAt
  have hd : ContDiffAt ℝ n f (L x) := h.contDiffAt
  have ho : IsOpen {y | AnalyticAt ℝ f y} := isOpen_iff_mem_nhds.mpr fun _ hy =>
    AnalyticAt.eventually_analyticAt hy
  have hc : ContDiffOn ℝ n f {y | AnalyticAt ℝ f y} :=
    fun y hy => (AnalyticAt.contDiffAt hy).contDiffWithinAt
  have he := L.iteratedFDerivWithin_comp_right hc ho.uniqueDiffOn
    (ho.preimage L.continuous).uniqueDiffOn (x := x) h (i := n) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (ho.preimage L.continuous).uniqueDiffOn h' h,
      iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn hd h] at he
  rw [R.iteratedFDeriv_comp_left h' le_rfl, he]
  refine (R.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hR).trans ?_)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) ?_)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    using pow_le_one₀ (norm_nonneg L) hL (n := n)

end SynchronousBinary.Tsirelson.Response.Flow
