import SynchronousBinary.Shared.Correlations.FiniteTensorCommuting
import SynchronousBinary.Shared.Correlations.ApproximateSynchrony
import SynchronousBinary.Shared.Correlations.DensityMomentError
import SynchronousBinary.Shared.Projections.SpectralObjectiveIntegral

/-! Matrix separating bounds for finite quantum tables, with an explicit synchrony error. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open GrowthAnalysis QuantumMatrices MatrixAnalysis CommutingStrategy
open scoped TensorProduct MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι]

def totalSynchronyError (p : Table ι) : ℝ := ∑ i, synchronyError p i

omit [Fintype ι] in
lemma tensor_synchronyError_eq {d e : ℕ}
    (E : ι → LocalSpace d →L[ℂ] LocalSpace d) (F : ι → LocalSpace e →L[ℂ] LocalSpace e)
    (ψ : BipartiteSpace d e) (hE : ∀ i, IsStarProjection (E i))
    (hF : ∀ i, IsStarProjection (F i)) (i : ι) :
    synchronyError (tensorTable E F ψ) i=
      ‖TensorProduct.mapL (E i) 1 ψ-TensorProduct.mapL 1 (F i) ψ‖ := by
  let A := fun i => TensorProduct.mapL (E i) (1 : LocalSpace e →L[ℂ] LocalSpace e)
  let B := fun i => TensorProduct.mapL (1 : LocalSpace d →L[ℂ] LocalSpace d) (F i)
  have hA : ∀ i, IsStarProjection (A i) := fun i =>
    ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.mpr
      (tensor_projection_isSymmetricProjection (E i) 1 (hE i) (.one _))
  have hB : ∀ i, IsStarProjection (B i) := fun i =>
    ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.mpr
      (tensor_projection_isSymmetricProjection 1 (F i) (.one _) (hF i))
  have ht : table A B ψ=tensorTable E F ψ := by
    funext i j a b
    unfold table
    dsimp only [A,B]
    rw [tensor_left_outcome,tensor_right_outcome,←TensorProduct.mapL_mul,mul_one,one_mul]
    rfl
  rw [←ht]
  exact synchronyError_eq A B ψ hA hB i

theorem tensor_objective_le {d e : ℕ} (c : ι → ι → ℝ) (r : ℝ)
    (hr : ∀ m : Moments ι, MatrixRealizable m → momentObjective c m ≤ r)
    (E : ι → LocalSpace d →L[ℂ] LocalSpace d) (F : ι → LocalSpace e →L[ℂ] LocalSpace e)
    (ψ : BipartiteSpace d e) (hψ : ‖ψ‖=1)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i))
    (t : ℝ) (ht : 0<t) :
    momentObjective c (tableMoments (tensorTable E F ψ)) ≤
      r+coefficientMass c*(totalSynchronyError (tensorTable E F ψ)+t+
        Real.sqrt 2*totalSynchronyError (tensorTable E F ψ)/t) := by
  let p := tensorTable E F ψ
  let P := fun i => localMatrix (F i)
  let D := densityRoot ψ
  have hP : ∀ i, IsStarProjection (P i) := fun i => localMatrix_isStarProjection (F i) (hF i)
  have hD : Matrix.IsHermitian D := (densityRoot_nonneg ψ).isSelfAdjoint.isHermitian
  have hn : rectHSNorm 1 D=1 := (densityRoot_norm ψ).trans hψ
  have hδ (i : ι) : synchronyError p i ≤ totalSynchronyError p := by
    unfold totalSynchronyError
    exact Finset.single_le_sum (fun k _ => show 0 ≤ synchronyError p k from Real.sqrt_nonneg _)
      (Finset.mem_univ i)
  have herr (i j : ι) :
      |tableMoments p i j-(P i*P j*(D*D)).trace.re| ≤ totalSynchronyError p := by
    have h := density_pair_moment_error_le ψ hψ (E i) (F i) (F j) (hE i) (hF i) (hF j)
    rw [←tensor_synchronyError_eq E F ψ hE hF] at h
    have hi := inner_re_symm (𝕜 := ℂ) (TensorProduct.mapL (E i) (F j) ψ) ψ
    change (inner ℂ (TensorProduct.mapL (E i) (F j) ψ) ψ).re=
      (inner ℂ ψ (TensorProduct.mapL (E i) (F j) ψ)).re at hi
    rw [hi,abs_sub_comm] at h
    exact h.trans (hδ i)
  have hc (i : ι) : rectHSNorm 1 (D*P i-P i*D) ≤ Real.sqrt 2*synchronyError p i := by
    have h := densityRoot_projection_commutator_le ψ (E i) (F i) (hE i) (hF i)
    rw [←tensor_synchronyError_eq E F ψ hE hF] at h
    simpa only [rectHSNorm_sub_comm] using h
  have hsum : (∑ i, rectHSNorm 1 (D*P i-P i*D)) ≤ Real.sqrt 2*totalSynchronyError p := by
    simpa only [totalSynchronyError,Finset.mul_sum] using Finset.sum_le_sum (fun i _ => hc i)
  have hb := density_objective_le c r hr P hP D hD hn t ht
  have hb' := hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right hsum ht.le)) (coefficientMass_nonneg c)))
  have he := (le_abs_self _).trans (momentObjective_error_le c (tableMoments p)
    (fun i j => (P i*P j*(D*D)).trace.re) (totalSynchronyError p) herr)
  change momentObjective c (tableMoments p) ≤ _
  linarith

theorem finiteTensor_objective_le (c : ι → ι → ℝ) (r : ℝ)
    (hr : ∀ m : Moments ι, MatrixRealizable m → momentObjective c m ≤ r)
    {p : Table ι} (hp : FiniteTensorRealizable p) (t : ℝ) (ht : 0<t) :
    momentObjective c (tableMoments p) ≤
      r+coefficientMass c*(totalSynchronyError p+t+Real.sqrt 2*totalSynchronyError p/t) := by
  rcases hp with ⟨d,e,_,_,E,F,ψ,hE,hF,hψ,rfl⟩
  exact tensor_objective_le c r hr E F ψ hψ hE hF t ht

end SynchronousBinary.QuantumCorrelations
