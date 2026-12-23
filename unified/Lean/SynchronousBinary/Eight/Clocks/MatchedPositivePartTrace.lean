import SynchronousBinary.Shared.Traces.VonNeumannPositivePartTrace
import SynchronousBinary.Shared.Projections.SpectralCoefficientTrace

/-! Pairwise moments of the eighth projection imply the variational
inequality for the actual positive parts in two different algebras. -/
noncomputable section
namespace SynchronousBinary.TracialPositivePart
open scoped ComplexOrder CStarAlgebra
variable {V B : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem positive_part_le_of_matched_support (M : VonNeumannAlgebra V)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (σ : B →ₚ[ℂ] ℂ)
    (hσ : ∀ a b, σ (a*b)=σ (b*a)) (H G : M.toStarSubalgebra) (K U P : B)
    (t : ℝ) (hH : IsSelfAdjoint H) (hG : IsSelfAdjoint G)
    (hK : IsSelfAdjoint K) (hU : IsSelfAdjoint U) (hP : IsStarProjection P)
    (hPH : (τ (VonNeumannOrder.support M (H+t • G)⁺*H)).re=(σ (P*K)).re)
    (hPG : (τ (VonNeumannOrder.support M (H+t • G)⁺*G)).re=(σ (P*U)).re) :
    (τ (H+t • G)⁺).re≤(σ (K+t • U)⁺).re := by
  have hX : IsSelfAdjoint (H+t • G) := hH.add ((IsSelfAdjoint.all t).smul hG)
  have hY : IsSelfAdjoint (K+t • U) := hK.add ((IsSelfAdjoint.all t).smul hU)
  have he : (τ (H+t • G)⁺).re=(σ (P*(K+t • U))).re := by
    rw [←positive_support_mul M (H+t • G) hX]
    simp only [mul_add,mul_smul_comm,map_add,FiniteSpectral.trace_smul_real,
      Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,hPH,hPG]
  rw [he]
  exact projection_pairing_le_posPart σ hσ P (K+t • U) hP hY

end SynchronousBinary.TracialPositivePart
