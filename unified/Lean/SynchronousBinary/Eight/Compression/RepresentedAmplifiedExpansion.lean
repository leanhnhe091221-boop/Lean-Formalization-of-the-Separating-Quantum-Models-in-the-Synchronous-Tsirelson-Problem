import SynchronousBinary.Shared.Projections.EmbeddedMatrixTraceExpansion
import SynchronousBinary.Shared.Analysis.RepresentedAmplifiedTrace
import SynchronousBinary.Shared.Projections.AmplifiedSpectralDefinitions

/-! The scalar matrix trace expansion in matrix-amplification coordinates.
The trace is constructed, and its mass is the matrix dimension, so the radius
and cubic remainder constant depend only on the original scalar matrix. -/
noncomputable section
namespace SynchronousBinary.MatrixSpectral
open scoped ComplexOrder CStarAlgebra BigOperators

lemma represented_quadratic {I A B : Type*} [Fintype I] [DecidableEq I]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (Φ : Matrix I I A ≃⋆ₐ[ℂ] B) (ρ : A →ₚ[ℂ] ℂ)
    {H : Matrix I I ℂ} (hH : H.IsHermitian) (U : B) :
    FiniteSpectral.spectralQuadratic (representedTrace Φ ρ)
      (fun r : Level hH => Φ (scalarEmbedding (projection hH r.val)))
      (fun r => r.val) U=amplifiedQuadratic ρ hH (Φ.symm U) := by
  classical
  unfold FiniteSpectral.spectralQuadratic amplifiedQuadratic
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  rw [representedTrace_block_square]

theorem represented_amplified_expansion {V I A : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [Fintype I] [DecidableEq I]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (M : VonNeumannAlgebra V) (Φ : Matrix I I A ≃⋆ₐ[ℂ] M.toStarSubalgebra)
    (ρ : A →ₚ[ℂ] ℂ) (hρ : ρ 1=1) (htr : ∀ a b, ρ (a*b)=ρ (b*a))
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (hinv : IsUnit H)
    (U : M.toStarSubalgebra) (hU : IsSelfAdjoint U) (hUnorm : ‖U‖≤1) :
    let T := representedTrace Φ ρ
    let φ := Φ.toStarAlgHom.comp (scalarEmbedding (A := A))
    let ν : Level hH → ℝ := fun r => r.val
    0<FiniteSpectral.expansionRadius ν ∧
      ∀ t : ℝ, |t|<FiniteSpectral.expansionRadius ν →
        |(T (φ H+t • U)⁺).re-
          ((T (φ H)⁺).re+t*(T (φ (positiveProjection hH)*U)).re+
            t^2*amplifiedQuadratic ρ hH (Φ.symm U))|≤
          ((Fintype.card I:ℝ)*FiniteSpectral.normalFormBound ν)*|t|^3 := by
  classical
  let T := representedTrace Φ ρ
  let φ := Φ.toStarAlgHom.comp (scalarEmbedding (A := A))
  obtain ⟨hT,hTtr⟩ := representedTrace_properties Φ ρ hρ htr
  have h := embedded_trace_expansion M φ T hTtr H hH hinv U hU hUnorm
  change T 1=(Fintype.card I:ℂ) at hT
  have hQ := represented_quadratic Φ ρ hH U
  change FiniteSpectral.spectralQuadratic T
    (fun r : Level hH => φ (projection hH r.val)) (fun r => r.val) U=_ at hQ
  dsimp only at h
  rw [hQ,hT,Complex.natCast_re] at h
  exact h

end SynchronousBinary.MatrixSpectral
