import SynchronousBinary.Shared.Projections.DiagonalPositiveTrace
import SynchronousBinary.Eight.Clocks.MatchedPositivePartTrace
import SynchronousBinary.Eight.Compression.QuadraticExpansionComparison

/-! Uniform second-order comparison in two represented matrix algebras.
The trace expansions and their common constant term are proved, not assumed. -/
noncomputable section
namespace SynchronousBinary.MatrixSpectral
open scoped ComplexOrder CStarAlgebra BigOperators
variable {I A B V W : Type*} [Fintype I] [DecidableEq I]
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem diagonal_projection_comparison
    (M : VonNeumannAlgebra V) (N : VonNeumannAlgebra W)
    (Φ : Matrix I I A ≃⋆ₐ[ℂ] M.toStarSubalgebra)
    (Ψ : Matrix I I B ≃⋆ₐ[ℂ] N.toStarSubalgebra)
    (ρ : A →ₚ[ℂ] ℂ) (σ : B →ₚ[ℂ] ℂ) (hρ : ρ 1=1) (hσ : σ 1=1)
    (hρtr : ∀ a b, ρ (a*b)=ρ (b*a)) (hσtr : ∀ a b, σ (a*b)=σ (b*a))
    (ν : I → ℝ) (hν : ∀ i, ν i≠0)
    (G : M.toStarSubalgebra) (U P : N.toStarSubalgebra)
    (hG : IsStarProjection G) (hU : IsStarProjection U) (hP : IsStarProjection P)
    (t : ℝ) (ht : 0<t) (hsmall : t<FiniteSpectral.expansionRadius ν) :
    let T := representedTrace Φ ρ
    let S := representedTrace Ψ σ
    let H := Φ (scalarEmbedding (scalarDiagonal ν))
    let K := Ψ (scalarEmbedding (scalarDiagonal ν))
    let E := Φ (scalarEmbedding (positiveDiagonal ν))
    let F := Ψ (scalarEmbedding (positiveDiagonal ν))
    let P₀ := VonNeumannOrder.support M (H+t • G)⁺
    (T (P₀*H)).re=(S (P*K)).re →
    (T (P₀*G)).re=(S (P*U)).re →
    (T (E*G)).re=(S (F*U)).re →
    diagonalQuadratic ρ ν (Φ.symm G)≤diagonalQuadratic σ ν (Ψ.symm U)+
      (2*(Fintype.card I:ℝ)*FiniteSpectral.normalFormBound ν)*t := by
  classical
  dsimp only
  intro hPH hPG hlinear
  have hs : |t|<FiniteSpectral.expansionRadius ν := by rwa [abs_of_pos ht]
  have h₁ := (represented_diagonal_expansion M Φ ρ hρ hρtr ν hν G
    hG.isSelfAdjoint (IsStarProjection.norm_le _ hG)).2 t hs
  have h₂ := (represented_diagonal_expansion N Ψ σ hσ hσtr ν hν U
    hU.isSelfAdjoint (IsStarProjection.norm_le _ hU)).2 t hs
  have hH : IsSelfAdjoint (Φ (scalarEmbedding (scalarDiagonal ν))) := by
    obtain ⟨he,_,_,hH,_⟩ := coordinate_spectral_resolution Φ ν
    rw [←hH]
    exact FiniteSpectral.operator_selfAdjoint _ he ν
  have hK : IsSelfAdjoint (Ψ (scalarEmbedding (scalarDiagonal ν))) := by
    obtain ⟨he,_,_,hK,_⟩ := coordinate_spectral_resolution Ψ ν
    rw [←hK]
    exact FiniteSpectral.operator_selfAdjoint _ he ν
  have hv := TracialPositivePart.positive_part_le_of_matched_support M
    (representedTrace Φ ρ) (representedTrace Ψ σ) (representedTrace_properties Ψ σ hσ hσtr).2
    _ G _ U P t hH hG.isSelfAdjoint hK hU.isSelfAdjoint hP hPH hPG
  rw [diagonal_positive_trace Φ ρ hρ ν hν,hlinear,abs_of_pos ht] at h₁
  rw [diagonal_positive_trace Ψ σ hσ ν hν,abs_of_pos ht] at h₂
  have hh := quadratic_expansion_comparison _ _ _ _ _ _ _ _ t ht hv h₁ h₂
  convert hh using 1
  ring

end SynchronousBinary.MatrixSpectral
