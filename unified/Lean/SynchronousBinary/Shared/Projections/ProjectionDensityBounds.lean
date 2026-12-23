import SynchronousBinary.Shared.Correlations.ReducedDensityMatrix
import SynchronousBinary.Shared.Projections.ProjectionSynchrony

/-! Density-square-root commutators controlled by projection synchrony. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.QuantumMatrices
open GrowthAnalysis MatrixAnalysis Matrix
open scoped TensorProduct MatrixOrder ComplexOrder Matrix.Norms.L2Operator

lemma localMatrix_isStarProjection {d : ℕ} (P : LocalSpace d →L[ℂ] LocalSpace d)
    (hP : IsStarProjection P) : IsStarProjection (localMatrix P) := by
  constructor
  · change localMatrix P * localMatrix P = localMatrix P
    rw [← localMatrix_mul, hP.isIdempotentElem.eq]
  · exact (localMatrix_isHermitian P hP.isSelfAdjoint).isSelfAdjoint

private lemma reflection_square {B : Type*} [Ring B] (p : B) (hp : p*p=p) :
    (p+p-1)*(p+p-1)=1 := by
  calc
    (p+p-1)*(p+p-1)=4*(p*p)-4*p+1 := by noncomm_ring
    _=1 := by rw [hp]; noncomm_ring

lemma projection_reflection_square {d : ℕ} (P : LocalSpace d →L[ℂ] LocalSpace d)
    (hP : IsStarProjection P) : ((2 : ℂ) • P - 1) * ((2 : ℂ) • P - 1) = 1 := by
  rw [two_smul ℂ P]
  exact reflection_square P hP.isIdempotentElem.eq

lemma projection_reflection_selfAdjoint {d : ℕ} (P : LocalSpace d →L[ℂ] LocalSpace d)
    (hP : IsStarProjection P) : IsSelfAdjoint ((2 : ℂ) • P - 1) := by
  rw [two_smul ℂ P]
  exact IsSelfAdjoint.sub (x := P + P) (y := (1 : LocalSpace d →L[ℂ] LocalSpace d))
    (IsSelfAdjoint.add (x := P) (y := P) hP.isSelfAdjoint hP.isSelfAdjoint)
    (IsSelfAdjoint.one (LocalSpace d →L[ℂ] LocalSpace d))


theorem densityRoot_projection_commutator_le {d e : ℕ} (ψ : BipartiteSpace d e)
    (P : LocalSpace d →L[ℂ] LocalSpace d) (R : LocalSpace e →L[ℂ] LocalSpace e)
    (hP : IsStarProjection P) (hR : IsStarProjection R) :
    rectHSNorm 1 (localMatrix R * densityRoot ψ - densityRoot ψ * localMatrix R) ≤
      Real.sqrt 2 * ‖TensorProduct.mapL P 1 ψ - TensorProduct.mapL 1 R ψ‖ := by
  have h := densityRoot_commutator_le ψ ((2 : ℂ) • P-1) ((2 : ℂ) • R-1)
    (projection_reflection_selfAdjoint P hP) (projection_reflection_square P hP)
    (projection_reflection_selfAdjoint R hR) (projection_reflection_square R hR)
  have hm : localMatrix ((2 : ℂ) • R-1)*densityRoot ψ -
      densityRoot ψ*localMatrix ((2 : ℂ) • R-1) =
      (2 : ℂ) • (localMatrix R*densityRoot ψ-densityRoot ψ*localMatrix R) := by
    rw [localMatrix_sub, localMatrix_smul, localMatrix_one]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    abel
  have hs : (((2 : ℂ) • R-1).lTensor (LocalSpace d) ψ -
      ((2 : ℂ) • P-1).rTensor (LocalSpace e) ψ) =
      (2 : ℂ) • (TensorProduct.mapL 1 R ψ-TensorProduct.mapL P 1 ψ) := by
    simp only [ContinuousLinearMap.lTensor_sub, ContinuousLinearMap.rTensor_sub,
      ContinuousLinearMap.lTensor_smul, ContinuousLinearMap.rTensor_smul,
      ContinuousLinearMap.lTensor_one, ContinuousLinearMap.rTensor_one,
      _root_.sub_apply, _root_.smul_apply, one_apply_eq_self]
    rw [ContinuousLinearMap.lTensor_eq_mapL, ContinuousLinearMap.rTensor_eq_mapL]
    change (2 : ℂ) • (TensorProduct.mapL 1 R ψ) - ψ -
      ((2 : ℂ) • (TensorProduct.mapL P 1 ψ) - ψ) = _
    rw [smul_sub]
    abel
  rw [hm, hs, rectHSNorm_smul, norm_smul, norm_sub_rev] at h
  norm_num only [Complex.norm_ofNat] at h
  nlinarith

theorem densityRoot_projection_commutator_sq_le {d e : ℕ} (ψ : BipartiteSpace d e)
    (P : LocalSpace d →L[ℂ] LocalSpace d) (R : LocalSpace e →L[ℂ] LocalSpace e)
    (hP : IsStarProjection P) (hR : IsStarProjection R) :
    rectHSNorm 1 (localMatrix R*densityRoot ψ-densityRoot ψ*localMatrix R)^2 ≤
      2 * ‖TensorProduct.mapL P 1 ψ-TensorProduct.mapL 1 R ψ‖^2 := by
  have h := densityRoot_projection_commutator_le ψ P R hP hR
  have hs := mul_self_le_mul_self (rectHSNorm_nonneg 1 _) h
  simpa only [← pow_two, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hs

end SynchronousBinary.QuantumMatrices
