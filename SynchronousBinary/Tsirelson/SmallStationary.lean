import SynchronousBinary.Tsirelson.UnbalancedLimitReduction

/-! Stationarity implies the range inclusion needed in (3.7). -/
namespace SynchronousBinary.Tsirelson.FourSubspaces
open Matrix MatrixAnalysis

theorem stationary_preserves {a : Fin 6 → ℝ} {d : ℕ} {P : Fin 4 → CMatrix d}
    (hp : ∀ i, IsMatrixProjection (P i)) (hst : StationaryFour a P) :
    ∀ i, ∀ v ∈ LinearMap.range (P i).mulVecLin,
      (∑ j, ((FourGraded.sixWeights a i j : ℝ) : ℂ) • (P j).mulVecLin v) ∈
        LinearMap.range (P i).mulVecLin := by
  intro i v hv
  let K := ∑ j, FourGraded.sixWeights a i j • P j
  have hfix : (P i).mulVec v = v := by
    obtain ⟨w, rfl⟩ := hv
    change (P i).mulVec ((P i).mulVec w) = (P i).mulVec w
    rw [Matrix.mulVec_mulVec, (hp i).1]
  refine ⟨K.mulVec v, ?_⟩
  change (P i).mulVec (K.mulVec v) = _
  rw [Matrix.mulVec_mulVec, show P i * K = K * P i from (hst i).eq,
    ← Matrix.mulVec_mulVec, hfix]
  simp [K, Matrix.sum_mulVec, Matrix.smul_mulVec, Complex.real_smul]

end SynchronousBinary.Tsirelson.FourSubspaces
