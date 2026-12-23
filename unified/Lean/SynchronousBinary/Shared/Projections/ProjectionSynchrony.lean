import SynchronousBinary.Shared.Correlations.CompletedSpatialTensor

/-! Quantitative synchrony follows from cross moments and both marginals. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
open ContinuousLinearMap
open scoped InnerProductSpace TensorProduct

lemma projection_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : H →L[ℂ] H) (hP : P.IsSymmetricProjection) (x : H) :
    ‖P x‖^2 = (inner ℂ (P x) x).re := by
  have hi : P (P x) = P x := congrArg (fun T : H →ₗ[ℂ] H => T x) hP.isIdempotentElem.eq
  have hs : inner ℂ (P (P x)) x = inner ℂ (P x) (P x) := hP.isSymmetric _ _
  rw [hi] at hs
  rw [hs]
  exact norm_sq_eq_re_inner (𝕜 := ℂ) _

lemma projection_discrepancy_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P R : H →L[ℂ] H) (hP : P.IsSymmetricProjection) (hR : R.IsSymmetricProjection) (x : H) :
    ‖P x - R x‖^2 = (inner ℂ (P x) x).re + (inner ℂ (R x) x).re -
      2 * (inner ℂ ((P*R) x) x).re := by
  have hs : inner ℂ (P x) (R x) = inner ℂ x ((P*R) x) := hP.isSymmetric _ _
  rw [norm_sub_sq (𝕜 := ℂ), projection_norm_sq P hP, projection_norm_sq R hR]
  simp only [hs, RCLike.re_eq_complex_re]
  have he : (inner ℂ x ((P*R) x)).re = (inner ℂ ((P*R) x) x).re := inner_re_symm (𝕜 := ℂ) x ((P*R) x)
  rw [he]
  ring

lemma tensor_projection_isSymmetricProjection
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (P : H →L[ℂ] H) (R : K →L[ℂ] K) (hP : IsStarProjection P) (hR : IsStarProjection R) :
    (TensorProduct.mapL P R).IsSymmetricProjection := by
  constructor
  · apply LinearMap.ext
    intro x
    have hm : TensorProduct.mapL P R * TensorProduct.mapL P R = TensorProduct.mapL P R := by
      rw [← TensorProduct.mapL_mul, hP.isIdempotentElem.eq, hR.isIdempotentElem.eq]
    exact congrArg (fun T : (H ⊗[ℂ] K) →L[ℂ] (H ⊗[ℂ] K) => T x) hm
  · intro x y
    change inner ℂ (TensorProduct.mapL P R x) y = inner ℂ x (TensorProduct.mapL P R y)
    simpa only [hP.isSelfAdjoint.star_eq, hR.isSelfAdjoint.star_eq] using mapL_inner_adjoint P R x y

theorem tensor_projection_discrepancy_sq
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (P : H →L[ℂ] H) (R : K →L[ℂ] K) (hP : IsStarProjection P) (hR : IsStarProjection R)
    (x : H ⊗[ℂ] K) :
    ‖TensorProduct.mapL P 1 x - TensorProduct.mapL 1 R x‖^2 =
      (inner ℂ (TensorProduct.mapL P 1 x) x).re +
      (inner ℂ (TensorProduct.mapL 1 R x) x).re - 2 * (inner ℂ (TensorProduct.mapL P R x) x).re := by
  have h := projection_discrepancy_sq (TensorProduct.mapL P (1 : K →L[ℂ] K))
    (TensorProduct.mapL (1 : H →L[ℂ] H) R)
    (tensor_projection_isSymmetricProjection P 1 hP (.one _))
    (tensor_projection_isSymmetricProjection 1 R (.one _) hR) x
  simpa only [← TensorProduct.mapL_mul, mul_one, one_mul] using h

theorem weighted_tensor_discrepancy_lt
    {L H K : Type*} [Fintype L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (P : H →L[ℂ] H) (R : K →L[ℂ] K) (hP : IsStarProjection P) (hR : IsStarProjection R)
    (w : L → ℝ) (x : L → H ⊗[ℂ] K) (t δ : ℝ)
    (hl : |(∑ l, w l*(inner ℂ (TensorProduct.mapL P 1 (x l)) (x l)).re)-t| < δ)
    (hr : |(∑ l, w l*(inner ℂ (TensorProduct.mapL 1 R (x l)) (x l)).re)-t| < δ)
    (hc : |(∑ l, w l*(inner ℂ (TensorProduct.mapL P R (x l)) (x l)).re)-t| < δ) :
    ∑ l, w l * ‖TensorProduct.mapL P 1 (x l)-TensorProduct.mapL 1 R (x l)‖^2 < 4*δ := by
  have he : (∑ l, w l * ‖TensorProduct.mapL P 1 (x l)-TensorProduct.mapL 1 R (x l)‖^2) =
      (∑ l, w l*(inner ℂ (TensorProduct.mapL P 1 (x l)) (x l)).re) +
      (∑ l, w l*(inner ℂ (TensorProduct.mapL 1 R (x l)) (x l)).re) -
      2*(∑ l, w l*(inner ℂ (TensorProduct.mapL P R (x l)) (x l)).re) := by
    simp_rw [tensor_projection_discrepancy_sq P R hP hR]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [he]
  have hl' := (abs_lt.mp hl).2
  have hr' := (abs_lt.mp hr).2
  have hc' := (abs_lt.mp hc).1
  linarith

end SynchronousBinary.GrowthAnalysis
