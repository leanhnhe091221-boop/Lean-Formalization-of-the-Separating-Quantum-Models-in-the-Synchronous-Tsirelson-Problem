import SynchronousBinary.Shared.Projections.DiagonalTraceExpansion

/-! The constant term of the diagonal trace expansion depends only on the
scalar levels, independently of the represented algebra and normalized trace. -/
noncomputable section
namespace SynchronousBinary.MatrixSpectral
open scoped ComplexOrder CStarAlgebra BigOperators
variable {I A B : Type*} [Fintype I] [DecidableEq I]
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem diagonal_positive_trace (Φ : Matrix I I A ≃⋆ₐ[ℂ] B)
    (ρ : A →ₚ[ℂ] ℂ) (hρ : ρ 1=1) (ν : I → ℝ) (hν : ∀ i, ν i≠0) :
    ((representedTrace Φ ρ) (Φ (scalarEmbedding (scalarDiagonal ν)))⁺).re=
      ∑ i with 0<ν i, ν i := by
  classical
  obtain ⟨he,horth,hsum,hH,hE⟩ := coordinate_spectral_resolution Φ ν
  have hp := FiniteSpectral.operator_positive_part _ he horth hsum ν hν
  rw [hH,hE] at hp
  rw [hp,←map_mul,←map_mul,representedTrace_map]
  simp only [←map_mul,scalarEmbedding_apply,positiveDiagonal,scalarDiagonal,
    Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_eq,map_smul,smul_eq_mul,hρ,
    mul_one,Complex.re_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0<ν i <;> simp [hi]

end SynchronousBinary.MatrixSpectral
