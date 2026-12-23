import SynchronousBinary.Eight.Kernels.WeightedSpectralRounding

/-! The specified trace has finite density models with controlled spectral rounding. -/
noncomputable section
namespace SynchronousBinary.GrowthAnalysis
open FourWordSpan Filter Topology MatrixAnalysis MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem exists_spectral_rounding_trace_model
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0)
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i))
    (hg : Tendsto (fun n : ℕ => (Module.finrank ℂ (wordSpace (K := ℂ) P n) : ℝ)^
      ((1 : ℝ)/n)) atTop (𝓝 1)) (ε : ℝ) (hε : 0<ε) :
    ∃ m : ℕ, 0<m ∧ ∃ (J : Type) (_ : Fintype J) (w : J → ℝ)
      (M : Fin 4 → CMatrix m) (D : J → CMatrix m),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k=1) ∧ (∀ i, IsStarProjection (M i)) ∧
      (∀ k, 0 ≤ D k) ∧ (∀ k, rectHSNorm 1 (D k)=1) ∧
      (∀ k, (D k*D k).trace=1) ∧
      (∀ (i j : Option (Fin 4)),
        |(∑ k, w k*(Option.elim' 1 M i*Option.elim' 1 M j*(D k*D k)).trace.re)-
          (τ (Option.elim' 1 P i*Option.elim' 1 P j)).re| < ε+2*Real.sqrt ε) ∧
      (∀ k, (∫ s in Set.Ioi (0:ℝ), rectHSNorm 1 (matrixSquareSpectralCut (D k) s)^2)=1) ∧
      (∀ i, ∑ k, w k*(∫ s, rectHSNorm 1
        (matrixSquareSpectralCut (D k) s*M i-M i*matrixSquareSpectralCut (D k) s)^2) < Real.sqrt (8*ε)) ∧
      ∀ k i s,
        IsStarProjection (matrixSquareSpectralCut (D k) s) ∧
        IsStarProjection (roundedSpectralProjection (D k) (M i) s) ∧
        roundedSpectralProjection (D k) (M i) s ≤ matrixSquareSpectralCut (D k) s ∧
        rectHSNorm 1 (M i*matrixSquareSpectralCut (D k) s-roundedSpectralProjection (D k) (M i) s)^2 ≤
          rectHSNorm 1 (matrixSquareSpectralCut (D k) s*M i-M i*matrixSquareSpectralCut (D k) s)^2 := by
  obtain ⟨m,hm,J,hJ,w,M,D,hw,hw1,hM,hD,hn,ht,he,hc⟩ :=
    exists_almost_central_density_model τ hτ htr hfaith P hP hg ε hε
  refine ⟨m,hm,J,hJ,w,M,D,hw,hw1,hM,hD,hn,ht,he,?_,?_,?_⟩
  · intro k
    rw [matrixSquareSpectralCut_mass_integral (hD k).isSelfAdjoint.isHermitian,hn k,one_pow]
  · intro i
    exact weighted_projection_spectral_coarea_lt w hw hw1 D (fun k => (hD k).isSelfAdjoint.isHermitian)
      hn (M i) (hM i) ε hε (hc i)
  · intro k i s
    exact ⟨matrixSquareSpectralCut_isStarProjection (hD k).isSelfAdjoint.isHermitian s,
      roundedSpectralProjection_spec (hD k).isSelfAdjoint.isHermitian (hM i) s⟩

end SynchronousBinary.GrowthAnalysis
