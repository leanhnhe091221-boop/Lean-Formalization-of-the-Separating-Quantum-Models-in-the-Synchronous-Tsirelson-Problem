import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Dimension-independent bounds for finite weighted sums of trace squares. -/
noncomputable section
namespace SynchronousBinary.TraceQuadratic
open scoped ComplexOrder BigOperators

lemma norm_sq_sub_le {V : Type*} [SeminormedAddCommGroup V] (a b : V) :
    |‖a‖^2-‖b‖^2|≤(‖a‖+‖b‖)*‖a-b‖ := by
  calc
    _ = (‖a‖+‖b‖)*|‖a‖-‖b‖| := by
      rw [show ‖a‖^2-‖b‖^2=(‖a‖+‖b‖)*(‖a‖-‖b‖) by ring,
        abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le a b) (by positivity)

theorem weighted_norm_squares_lipschitz {I V : Type*} [Fintype I]
    [SeminormedAddCommGroup V] (w : I → ℝ) (C : ℝ) (hC : 0≤C)
    (hw : ∀ i, 0≤w i ∧ w i≤C) (a b : I → V) :
    |(∑ i, w i*‖a i‖^2)-(∑ i, w i*‖b i‖^2)|≤
      C*(Real.sqrt (∑ i, ‖a i‖^2)+Real.sqrt (∑ i, ‖b i‖^2))*
        Real.sqrt (∑ i, ‖a i-b i‖^2) := by
  calc
    _ = |∑ i, w i*(‖a i‖^2-‖b i‖^2)| := by rw [←Finset.sum_sub_distrib]; congr 1; simp [mul_sub]
    _ ≤ ∑ i, |w i*(‖a i‖^2-‖b i‖^2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, C*((‖a i‖+‖b i‖)*‖a i-b i‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (hw i).1]
      exact mul_le_mul (hw i).2 (norm_sq_sub_le _ _) (abs_nonneg _) hC
    _ = C*((∑ i, ‖a i‖*‖a i-b i‖)+(∑ i, ‖b i‖*‖a i-b i‖)) := by
      simp only [add_mul,Finset.mul_sum,Finset.sum_add_distrib,mul_add]
    _ ≤ C*(Real.sqrt (∑ i, ‖a i‖^2)*Real.sqrt (∑ i, ‖a i-b i‖^2)+
        Real.sqrt (∑ i, ‖b i‖^2)*Real.sqrt (∑ i, ‖a i-b i‖^2)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)) hC
    _ = _ := by ring

theorem weighted_trace_squares_lipschitz {I A : Type*} [Fintype I]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (w : I → ℝ) (C : ℝ) (hC : 0≤C)
    (hw : ∀ i, 0≤w i ∧ w i≤C) (a b : I → A) :
    |(∑ i, w i*(τ (star (a i)*a i)).re)-(∑ i, w i*(τ (star (b i)*b i)).re)|≤
      C*(Real.sqrt (∑ i, (τ (star (a i)*a i)).re)+
        Real.sqrt (∑ i, (τ (star (b i)*b i)).re))*
        Real.sqrt (∑ i, (τ (star (a i-b i)*(a i-b i))).re) := by
  have hs (x : A) : ‖τ.toPreGNS x‖^2=(τ (star x*x)).re := by
    rw [PositiveLinearMap.preGNS_norm_def,PositiveLinearMap.ofPreGNS_toPreGNS]
    exact Real.sq_sqrt (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg x))).1
  simpa only [←map_sub,hs] using
    weighted_norm_squares_lipschitz w C hC hw (fun i => τ.toPreGNS (a i))
      (fun i => τ.toPreGNS (b i))

end SynchronousBinary.TraceQuadratic
