import SynchronousBinary.Shared.Correlations.DensityMomentError

/-! Quantitative density estimates for finite convex mixtures of unit vectors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.QuantumMatrices
open GrowthAnalysis MatrixAnalysis
open scoped TensorProduct

lemma weighted_sum_sq_le {J : Type*} [Fintype J] (w x : J → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) :
    (∑ k, w k*x k)^2 ≤ ∑ k, w k*(x k)^2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun k => w k*x k) (f := w) (g := fun k => w k*(x k)^2)
    (fun k _ => hw k) (fun k _ => mul_nonneg (hw k) (sq_nonneg _))
    (fun k _ => by nlinarith only [sq_nonneg (w k*x k)])
  simpa only [hw1, one_mul] using h

lemma weighted_density_commutator_sq_lt {d e : ℕ} {J : Type*} [Fintype J]
    (w : J → ℝ) (hw : ∀ k, 0 ≤ w k) (ψ : J → BipartiteSpace d e)
    (P : LocalSpace d →L[ℂ] LocalSpace d) (R : LocalSpace e →L[ℂ] LocalSpace e)
    (hP : IsStarProjection P) (hR : IsStarProjection R) (ε : ℝ)
    (hs : ∑ k, w k*‖TensorProduct.mapL P 1 (ψ k)-TensorProduct.mapL 1 R (ψ k)‖^2 < 4*ε) :
    ∑ k, w k*rectHSNorm 1 (localMatrix R*densityRoot (ψ k)-densityRoot (ψ k)*localMatrix R)^2 < 8*ε := by
  calc
    _ ≤ ∑ k, w k*(2*‖TensorProduct.mapL P 1 (ψ k)-TensorProduct.mapL 1 R (ψ k)‖^2) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (densityRoot_projection_commutator_sq_le (ψ k) P R hP hR) (hw k)
    _ = 2*(∑ k, w k*‖TensorProduct.mapL P 1 (ψ k)-TensorProduct.mapL 1 R (ψ k)‖^2) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    _ < 8*ε := by linarith

lemma weighted_density_pair_moment_error_lt {d e : ℕ} {J : Type*} [Fintype J]
    (w : J → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (ψ : J → BipartiteSpace d e) (hψ : ∀ k, ‖ψ k‖ = 1)
    (P : LocalSpace d →L[ℂ] LocalSpace d) (R S : LocalSpace e →L[ℂ] LocalSpace e)
    (hP : IsStarProjection P) (hR : IsStarProjection R) (hS : IsStarProjection S)
    (ε : ℝ) (hε : 0 < ε)
    (hs : ∑ k, w k*‖TensorProduct.mapL P 1 (ψ k)-TensorProduct.mapL 1 R (ψ k)‖^2 < 4*ε) :
    |(∑ k, w k*(localMatrix R*localMatrix S*(densityRoot (ψ k)*densityRoot (ψ k))).trace.re) -
      ∑ k, w k*(inner ℂ (TensorProduct.mapL P S (ψ k)) (ψ k)).re| < 2*Real.sqrt ε := by
  have hcs := weighted_sum_sq_le w
    (fun k => ‖TensorProduct.mapL P 1 (ψ k)-TensorProduct.mapL 1 R (ψ k)‖) hw hw1
  have hbound : (∑ k, w k*‖TensorProduct.mapL P 1 (ψ k)-TensorProduct.mapL 1 R (ψ k)‖) <
      2*Real.sqrt ε := by
    have hr := Real.sq_sqrt hε.le
    have hr0 := Real.sqrt_nonneg ε
    nlinarith
  refine lt_of_le_of_lt ?_ hbound
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k, |w k*(localMatrix R*localMatrix S*(densityRoot (ψ k)*densityRoot (ψ k))).trace.re -
      w k*(inner ℂ (TensorProduct.mapL P S (ψ k)) (ψ k)).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun k _ => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw k)]
      exact mul_le_mul_of_nonneg_left (density_pair_moment_error_le (ψ k) (hψ k) P R S hP hR hS) (hw k)

end SynchronousBinary.QuantumMatrices
