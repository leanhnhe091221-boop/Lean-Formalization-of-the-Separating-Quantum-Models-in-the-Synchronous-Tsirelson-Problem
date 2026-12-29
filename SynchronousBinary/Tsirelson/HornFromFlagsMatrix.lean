import SynchronousBinary.Tsirelson.HornGrid

/-! A finite-dimensional flag model can be expressed in an orthonormal
basis without changing the ordinary operator trace. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open MatrixAnalysis
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra

theorem unitary_matrix_model_complex (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    ∃ Φ : (H →L[ℂ] H) →⋆ₐ[ℂ] CMatrix (Module.finrank ℂ H),
      ∀ x, Matrix.trace (Φ x) = LinearMap.trace ℂ H x.toLinearMap := by
  let b := stdOrthonormalBasis ℂ H
  let Φ : (H →L[ℂ] H) →⋆ₐ[ℂ] CMatrix (Module.finrank ℂ H) := {
    toFun x := LinearMap.toMatrixOrthonormal b x.toLinearMap
    map_one' := by simp
    map_zero' := by simp
    map_add' := by intros; simp
    map_mul' := by
      intros
      rw [ContinuousLinearMap.toLinearMap_mul,map_mul]
    commutes' := by
      intro z
      simp only [Algebra.algebraMap_eq_smul_one,ContinuousLinearMap.toLinearMap_smul,
        ContinuousLinearMap.toLinearMap_one,map_smul,map_one]
    map_star' := by
      intro a
      change LinearMap.toMatrixOrthonormal b a.adjoint.toLinearMap = _
      rw [← ContinuousLinearMap.adjoint_toLinearMap]
      exact map_star (LinearMap.toMatrixOrthonormal b) _ }
  exact ⟨Φ, fun x => (LinearMap.trace_eq_matrix_trace ℂ b.toBasis x.toLinearMap).symm⟩

theorem unitary_matrix_model (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H] :
    ∃ Φ : (H →L[ℂ] H) →⋆ₐ[ℝ] CMatrix (Module.finrank ℂ H),
      ∀ x, Matrix.trace (Φ x) = LinearMap.trace ℂ H x.toLinearMap := by
  obtain ⟨Φ,hΦ⟩ := unitary_matrix_model_complex H
  exact ⟨{ __ := Φ.toAlgHom.restrictScalars ℝ, map_star' := map_star Φ },hΦ⟩

end SynchronousBinary.Tsirelson.Weighted.Horn
