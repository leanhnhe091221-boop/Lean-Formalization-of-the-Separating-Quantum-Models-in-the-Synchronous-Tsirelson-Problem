import SynchronousBinary.Shared.Projections.EmbeddedMatrixSpectralResolution
import SynchronousBinary.Shared.Projections.FiniteSpectralTraceExpansion

/-! Uniform trace expansion for any represented invertible Hermitian scalar
matrix, using distinct eigenvalues and their full eigenspace projections. -/
noncomputable section
namespace SynchronousBinary.MatrixSpectral
open scoped ComplexOrder CStarAlgebra BigOperators

theorem embedded_trace_expansion {V I : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [Fintype I] [DecidableEq I]
    (M : VonNeumannAlgebra V) (φ : Matrix I I ℂ →⋆ₐ[ℂ] M.toStarSubalgebra)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (hinv : IsUnit H)
    (U : M.toStarSubalgebra) (hU : IsSelfAdjoint U) (hUnorm : ‖U‖≤1) :
    let ν : Level hH → ℝ := fun r => r.val
    let e : Level hH → M.toStarSubalgebra := fun r => φ (projection hH r.val)
    0<FiniteSpectral.expansionRadius ν ∧
      ∀ t : ℝ, |t|<FiniteSpectral.expansionRadius ν →
        |(τ (φ H+t • U)⁺).re-
          ((τ (φ H)⁺).re+t*(τ (φ (positiveProjection hH)*U)).re+
            t^2*FiniteSpectral.spectralQuadratic τ e ν U)|≤
          ((τ 1).re*FiniteSpectral.normalFormBound ν)*|t|^3 := by
  classical
  obtain ⟨he,horth,hsum,hres,hpos⟩ := embedded_resolution φ hH
  have h := FiniteSpectral.positive_part_trace_expansion M τ htr
    (fun r : Level hH => φ (projection hH r.val)) he horth hsum
    (fun r => r.val) (level_ne_zero hH hinv) U hU hUnorm
  rw [hres,hpos] at h
  exact h

end SynchronousBinary.MatrixSpectral
