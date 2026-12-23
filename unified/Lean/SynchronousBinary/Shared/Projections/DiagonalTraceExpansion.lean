import SynchronousBinary.Shared.Projections.DiagonalSpectralResolution
import SynchronousBinary.Eight.Compression.RepresentedAmplifiedExpansion
import SynchronousBinary.Eight.Compression.QuadraticExpansionUniqueness

/-! Trace expansion in diagonal coordinates and its equality with the
quadratic coefficient grouped by scalar eigenvalues. -/
noncomputable section
namespace SynchronousBinary.MatrixSpectral
open scoped ComplexOrder CStarAlgebra BigOperators
variable {V I A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable [Fintype I] [DecidableEq I] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem represented_diagonal_expansion (M : VonNeumannAlgebra V)
    (Φ : Matrix I I A ≃⋆ₐ[ℂ] M.toStarSubalgebra)
    (ρ : A →ₚ[ℂ] ℂ) (hρ : ρ 1=1) (htr : ∀ a b, ρ (a*b)=ρ (b*a))
    (ν : I → ℝ) (hν : ∀ i, ν i≠0) (U : M.toStarSubalgebra)
    (hU : IsSelfAdjoint U) (hUnorm : ‖U‖≤1) :
    let T := representedTrace Φ ρ
    let H := Φ (scalarEmbedding (scalarDiagonal ν))
    let E := Φ (scalarEmbedding (positiveDiagonal ν))
    0<FiniteSpectral.expansionRadius ν ∧
      ∀ t : ℝ, |t|<FiniteSpectral.expansionRadius ν →
        |(T (H+t • U)⁺).re-((T H⁺).re+t*(T (E*U)).re+
          t^2*diagonalQuadratic ρ ν (Φ.symm U))|≤
        ((Fintype.card I:ℝ)*FiniteSpectral.normalFormBound ν)*|t|^3 := by
  classical
  obtain ⟨he,horth,hsum,hH,hE⟩ := coordinate_spectral_resolution Φ ν
  obtain ⟨hT,hTtr⟩ := representedTrace_properties Φ ρ hρ htr
  have h := FiniteSpectral.positive_part_trace_expansion M (representedTrace Φ ρ) hTtr
    (fun i => Φ (Matrix.single i i 1)) he horth hsum ν hν U hU hUnorm
  rw [hH,hE,diagonal_quadratic,hT,Complex.natCast_re] at h
  exact h

theorem amplifiedQuadratic_diagonal (M : VonNeumannAlgebra V)
    (Φ : Matrix I I A ≃⋆ₐ[ℂ] M.toStarSubalgebra)
    (ρ : A →ₚ[ℂ] ℂ) (hρ : ρ 1=1) (htr : ∀ a b, ρ (a*b)=ρ (b*a))
    (ν : I → ℝ) (hν : ∀ i, ν i≠0) (U : M.toStarSubalgebra)
    (hU : IsSelfAdjoint U) (hUnorm : ‖U‖≤1) :
    amplifiedQuadratic ρ (scalarDiagonal_hermitian ν) (Φ.symm U)=
      diagonalQuadratic ρ ν (Φ.symm U) := by
  let T := representedTrace Φ ρ
  let H := Φ (scalarEmbedding (scalarDiagonal ν))
  obtain ⟨hr₁,h₁⟩ := represented_amplified_expansion M Φ ρ hρ htr
    (scalarDiagonal ν) (scalarDiagonal_hermitian ν) (scalarDiagonal_isUnit ν hν) U hU hUnorm
  obtain ⟨hr₂,h₂⟩ := represented_diagonal_expansion M Φ ρ hρ htr ν hν U hU hUnorm
  exact quadratic_expansion_unique (fun t => (T (H+t • U)⁺).re) (T H⁺).re
    _ _ _ _ _ _ _ _ hr₁ hr₂ h₁ h₂

end SynchronousBinary.MatrixSpectral
