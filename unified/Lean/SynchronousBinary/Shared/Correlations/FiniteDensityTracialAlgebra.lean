import SynchronousBinary.Eight.Kernels.WeightedMatrixTrace
import SynchronousBinary.Shared.Correlations.FiniteDensityTensorRealization

/-! Actual finite-dimensional matrix star subalgebras realize the traces of synchronous strategies. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open CommutingStrategy
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ι : Type*}

theorem finiteDensity_tracial_algebra {p : Table ι} (hp : FiniteDensityRealizable p) :
    ∃ (d : ℕ), 0<d ∧ ∃ S : StarSubalgebra ℂ (Matrix (Fin d) (Fin d) ℂ),
      FiniteDimensional ℂ S ∧ IsClosed (S : Set (Matrix (Fin d) (Fin d) ℂ)) ∧
      ∃ (τ : S →ₚ[ℂ] ℂ) (P : ι → S), τ 1=1 ∧ (∀ X Y : S, τ (X*Y)=τ (Y*X)) ∧
        (∀ i, IsStarProjection (P i)) ∧
        ∀ i j a b, p i j a b=(τ (outcome (P i) a*outcome (P j) b)).re := by
  rcases hp with ⟨d,hd,ρ,hρ,htr,P,hP,hc,hp⟩
  let S := densityCentralizer ρ
  let Q : ι → S := fun i => ⟨P i,(densityCentralizer_mem ρ (P i) hρ).mpr (hc i)⟩
  have hdim : FiniteDimensional ℂ S := FiniteDimensional.of_injective S.subtype.toLinearMap
    (fun _ _ h => Subtype.ext h)
  refine ⟨d,hd,S,hdim,densityCentralizer_isClosed ρ,centralizerTrace ρ hρ,Q,
    centralizerTrace_one ρ hρ htr,centralizerTrace_cyclic ρ hρ,?_,?_⟩
  · intro i
    constructor
    · apply Subtype.ext
      exact (hP i).isIdempotentElem.eq
    · apply Subtype.ext
      exact (hP i).isSelfAdjoint.star_eq
  · intro i j a b
    cases a <;> cases b <;> exact hp i j _ _

theorem finiteTensor_synchronous_tracial_algebra {p : Table ι} (hp : FiniteTensorRealizable p)
    (hs : ∀ i a b, a≠b → p i i a b=0) :
    ∃ (d : ℕ), 0<d ∧ ∃ S : StarSubalgebra ℂ (Matrix (Fin d) (Fin d) ℂ),
      FiniteDimensional ℂ S ∧ IsClosed (S : Set (Matrix (Fin d) (Fin d) ℂ)) ∧
      ∃ (τ : S →ₚ[ℂ] ℂ) (P : ι → S), τ 1=1 ∧ (∀ X Y : S, τ (X*Y)=τ (Y*X)) ∧
        (∀ i, IsStarProjection (P i)) ∧
        ∀ i j a b, p i j a b=(τ (outcome (P i) a*outcome (P j) b)).re := by
  exact finiteDensity_tracial_algebra (finiteTensor_density_realizable hp hs)

end SynchronousBinary.QuantumCorrelations
