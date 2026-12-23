import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic

/-! A continuous test function on the unit interval has an arbitrarily small
constant error plus a linear modulus. No Lipschitz hypothesis is required. -/
namespace SynchronousBinary

theorem continuous_test_estimate (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    (ε : ℝ) (hε : 0<ε) :
    ∃ L : ℝ, 0≤L ∧ ∀ x∈Set.Icc (0:ℝ) 1, ∀ y∈Set.Icc (0:ℝ) 1,
      |f x-f y|≤ε+L*|x-y| := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hC0 : 0≤C := (norm_nonneg _).trans (hC 0 ⟨le_rfl,by norm_num⟩)
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) ε hε
  refine ⟨2*C/δ,by positivity,?_⟩
  intro x hx y hy
  by_cases hxy : |x-y|<δ
  · have hh := hd x hx y hy (by simpa only [Real.dist_eq] using hxy)
    rw [Real.dist_eq] at hh
    exact hh.le.trans (le_add_of_nonneg_right (by positivity))
  · have hb : |f x-f y|≤2*C := by
      have hx' := hC x hx
      have hy' := hC y hy
      simp only [Real.norm_eq_abs] at hx' hy'
      exact (abs_sub _ _).trans (by linarith)
    have hs : 2*C≤(2*C/δ)*|x-y| := by
      calc
        2*C=(2*C/δ)*δ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt hxy) (by positivity)
    linarith

end SynchronousBinary
