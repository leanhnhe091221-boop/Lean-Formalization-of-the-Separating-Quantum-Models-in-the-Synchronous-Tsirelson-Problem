import SynchronousBinary.Matrix.Spectral.MatrixMomentObjective
import SynchronousBinary.Shared.Projections.SpectralMomentLayerCake
import SynchronousBinary.Shared.Projections.ProjectionSpectralCoarea

/-! Integrate a matrix-model separating bound over the spectral cuts of a density. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.MatrixAnalysis
open MeasureTheory Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] {d : ℕ}

lemma cutEnergy_integrable (P : I → CMatrix d) (hP : ∀ i, IsStarProjection (P i))
    {D : CMatrix d} (hD : Matrix.IsHermitian D) :
    Integrable (fun s => cutEnergy P (matrixSquareSpectralCut D s)) := by
  apply integrable_finsetSum
  intro i _
  exact matrixSquareSpectralCut_intertwiner_integrable hD hD (P i)

lemma cutEnergy_positive_integral_le (P : I → CMatrix d) (hP : ∀ i, IsStarProjection (P i))
    {D : CMatrix d} (hD : Matrix.IsHermitian D) :
    (∫ s in Set.Ioi (0:ℝ), cutEnergy P (matrixSquareSpectralCut D s)) ≤
      ∑ i, rectHSNorm 1 D*rectHSNorm 1 (D*P i-P i*D) := by
  have he := cutEnergy_integrable P hP hD
  calc
    _ ≤ ∫ s, cutEnergy P (matrixSquareSpectralCut D s) :=
      integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun s => cutEnergy_nonneg P _) he
    _ = ∑ i, ∫ s, rectHSNorm 1 (matrixSquareSpectralCut D s*P i-P i*matrixSquareSpectralCut D s)^2 := by
      exact integral_finsetSum _ (fun i _ => matrixSquareSpectralCut_intertwiner_integrable hD hD (P i))
    _ ≤ _ := Finset.sum_le_sum fun i _ => matrixSquareSpectralCut_projection_coarea hD (hP i)

lemma spectral_objective_integrable (c : I → I → ℝ) (P : I → CMatrix d)
    (hP : ∀ i, IsStarProjection (P i)) {D : CMatrix d} (hD : Matrix.IsHermitian D) :
    IntegrableOn (fun s => momentObjective c (fun i j => (P i*P j*matrixSquareSpectralCut D s).trace.re))
      (Set.Ioi (0:ℝ)) := by
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact (spectral_cut_pair_integrable hD (P i) (P j) (hP i).isSelfAdjoint).const_mul (c i j)

lemma spectral_objective_integral (c : I → I → ℝ) (P : I → CMatrix d)
    (hP : ∀ i, IsStarProjection (P i)) {D : CMatrix d} (hD : Matrix.IsHermitian D) :
    (∫ s in Set.Ioi (0:ℝ), momentObjective c (fun i j => (P i*P j*matrixSquareSpectralCut D s).trace.re)) =
      momentObjective c (fun i j => (P i*P j*(D*D)).trace.re) := by
  unfold momentObjective
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · simp only [integral_const_mul,spectral_cut_pair_integral hD _ _ (hP i).isSelfAdjoint]
    · intro j _
      exact (spectral_cut_pair_integrable hD (P i) (P j) (hP i).isSelfAdjoint).const_mul _
  · intro i _
    exact integrable_finsetSum _ (fun j _ =>
      (spectral_cut_pair_integrable hD (P i) (P j) (hP i).isSelfAdjoint).const_mul _)

theorem density_objective_le (c : I → I → ℝ) (r : ℝ)
    (hr : ∀ m : Moments I, MatrixRealizable m → momentObjective c m ≤ r)
    (P : I → CMatrix d) (hP : ∀ i, IsStarProjection (P i))
    (D : CMatrix d) (hD : Matrix.IsHermitian D) (hn : rectHSNorm 1 D=1)
    (t : ℝ) (ht : 0<t) :
    momentObjective c (fun i j => (P i*P j*(D*D)).trace.re) ≤
      r+coefficientMass c*(t+(∑ i, rectHSNorm 1 (D*P i-P i*D))/t) := by
  let mass (s : ℝ) := rectHSNorm 1 (matrixSquareSpectralCut D s)^2
  let energy (s : ℝ) := cutEnergy P (matrixSquareSpectralCut D s)
  have hm : IntegrableOn mass (Set.Ioi (0:ℝ)) := spectral_cut_mass_integrable hD
  have he : IntegrableOn energy (Set.Ioi (0:ℝ)) := (cutEnergy_integrable P hP hD).restrict
  have hb : IntegrableOn (fun s => r*mass s+coefficientMass c*(t*mass s+energy s/t)) (Set.Ioi (0:ℝ)) :=
    (hm.const_mul r).add (((hm.const_mul t).add (he.div_const t)).const_mul (coefficientMass c))
  have h := integral_mono (spectral_objective_integrable c P hP hD) hb
    (fun s => compressed_objective_le c r hr P hP (matrixSquareSpectralCut D s)
      (matrixSquareSpectralCut_isStarProjection hD s) t ht)
  have hmass : (∫ s in Set.Ioi (0:ℝ), mass s)=1 := by
    rw [matrixSquareSpectralCut_mass_integral hD,hn,one_pow]
  have henergy : (∫ s in Set.Ioi (0:ℝ), energy s) ≤ ∑ i, rectHSNorm 1 (D*P i-P i*D) := by
    simpa only [hn,one_mul] using cutEnergy_positive_integral_le P hP hD
  have hiadd := integral_add (hm.const_mul r)
    (((hm.const_mul t).add (he.div_const t)).const_mul (coefficientMass c))
  have hiinner := integral_add (hm.const_mul t) (he.div_const t)
  simp only [Pi.add_apply] at hiadd hiinner
  rw [spectral_objective_integral c P hP hD,hiadd,integral_const_mul,
    integral_const_mul,hiinner,integral_const_mul,integral_div,hmass,mul_one,mul_one] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right henergy ht.le)) (coefficientMass_nonneg c)))

end SynchronousBinary.MatrixAnalysis
