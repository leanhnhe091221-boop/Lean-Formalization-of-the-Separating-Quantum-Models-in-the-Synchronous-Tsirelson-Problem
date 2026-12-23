import SynchronousBinary.Shared.Projections.SpectralObjectiveIntegral
import SynchronousBinary.Eight.Kernels.WeightedDensityBounds

/-! Transfer matrix-model bounds through finite mixtures of almost central densities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.MatrixAnalysis
variable {N : ℕ}
open Matrix QuantumMatrices
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

lemma momentObjective_weighted_sum {I J : Type*} [Fintype I] [Fintype J]
    (c : I → I → ℝ) (w : J → ℝ) (x : J → Moments I) :
    momentObjective c (fun i j => ∑ k, w k*x k i j) = ∑ k, w k*momentObjective c (x k) := by
  simp only [momentObjective,Finset.mul_sum]
  calc
    _ = ∑ i, ∑ k, ∑ j, c i j*(w k*x k i j) := by
      apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, c i j*(w k*x k i j) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring

lemma weighted_affine_sum {J : Type*} [Fintype J] (w x : J → ℝ)
    (hw : ∑ k, w k=1) (r C t : ℝ) :
    (∑ k, w k*(r+C*(t+x k/t))) = r+C*(t+(∑ k, w k*x k)/t) := by
  calc
    _ = ∑ k, (w k*(r+C*t)+(C/t)*(w k*x k)) := by
      apply Finset.sum_congr rfl; intro k _; ring
    _ = (∑ k, w k)*(r+C*t)+(C/t)*(∑ k, w k*x k) := by
      rw [Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
    _ = _ := by rw [hw]; ring

theorem weighted_density_objective_le {d : ℕ} {J : Type*} [Fintype J]
    (c : Fin N → Fin N → ℝ) (r : ℝ)
    (hr : ∀ m : Moments (Fin N), MatrixRealizable m → momentObjective c m ≤ r)
    (w : J → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k=1)
    (P : Fin N → CMatrix d) (hP : ∀ i, IsStarProjection (P i))
    (D : J → CMatrix d) (hD : ∀ k, Matrix.IsHermitian (D k)) (hn : ∀ k, rectHSNorm 1 (D k)=1)
    (ε : ℝ) (hε : 0<ε)
    (hc : ∀ i, ∑ k, w k*rectHSNorm 1 (P i*D k-D k*P i)^2 < 8*ε)
    (t : ℝ) (ht : 0<t) :
    momentObjective c (fun i j => ∑ k, w k*(P i*P j*(D k*D k)).trace.re) ≤
      r+coefficientMass c*(t+(N:ℝ)*Real.sqrt (8*ε)/t) := by
  have hb (i : Fin N) : ∑ k, w k*rectHSNorm 1 (D k*P i-P i*D k) ≤ Real.sqrt (8*ε) := by
    have hcs := weighted_sum_sq_le w (fun k => rectHSNorm 1 (P i*D k-D k*P i)) hw hw1
    have hs := Real.sq_sqrt (show 0 ≤ 8*ε by positivity)
    have hs0 := Real.sqrt_nonneg (8*ε)
    have he (k : J) : rectHSNorm 1 (D k*P i-P i*D k)=rectHSNorm 1 (P i*D k-D k*P i) :=
      rectHSNorm_sub_comm 1 _ _
    simp_rw [he]
    nlinarith [hc i]
  have hsum : (∑ k, w k*(∑ i, rectHSNorm 1 (D k*P i-P i*D k))) ≤ (N:ℝ)*Real.sqrt (8*ε) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
      Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb i)
  rw [momentObjective_weighted_sum]
  calc
    _ ≤ ∑ k, w k*(r+coefficientMass c*(t+(∑ i, rectHSNorm 1 (D k*P i-P i*D k))/t)) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (density_objective_le c r hr P hP (D k) (hD k) (hn k) t ht) (hw k)
    _ = r+coefficientMass c*(t+(∑ k, w k*(∑ i, rectHSNorm 1 (D k*P i-P i*D k)))/t) :=
      weighted_affine_sum w _ hw1 r _ t
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_right hsum ht.le)) (coefficientMass_nonneg c))

end SynchronousBinary.MatrixAnalysis
