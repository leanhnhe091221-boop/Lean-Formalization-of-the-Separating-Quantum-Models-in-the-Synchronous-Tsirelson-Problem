import SynchronousBinary.Shared.Traces.FiniteTracialMomentCorrespondence

/-! The finite tracial moment predicate is equivalent to actual finite-dimensional
von Neumann realizations with faithful normalized traces, normal on projection joins. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open scoped ComplexOrder
variable {ι : Type*}

theorem finiteTracial_iff_faithful_vonNeumann (m : Moments ι) :
    FiniteTracialRealizable m ↔
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
        ∃ (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (P : ι → M.toStarSubalgebra),
          FiniteDimensional ℂ H ∧ FiniteDimensional ℂ M.toStarSubalgebra ∧
          τ 1=1 ∧ (∀ a b, τ (a*b)=τ (b*a)) ∧
          (∀ a, τ (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnProjections M τ ∧
          (∀ i, IsStarProjection (P i)) ∧ ∀ i j, m i j=(τ (P i*P j)).re := by
  constructor
  · intro hm
    have hp := finite_tracial_binaryTable hm
    have h := finiteTensor_synchronous_faithful_realization hp.1 hp.2.synchronous
    rcases h with ⟨H,hN,hI,hC,M,τ,P,hH,hM,h1,htr,hfaith,hnormal,hP,ht⟩
    refine ⟨H,hN,hI,hC,M,τ,P,hH,hM,h1,htr,hfaith,hnormal,hP,?_⟩
    intro i j
    simpa only [binaryTable,CommutingStrategy.outcome,if_pos] using ht i j true true
  · rintro ⟨H,hN,hI,hC,M,τ,P,_,hM,h1,htr,_,_,hP,ht⟩
    letI := hM
    have hpos (a : M.toStarSubalgebra) : 0≤τ (star a*a) := by
      apply τ.map_nonneg
      change 0≤star (a : H →L[ℂ] H)*(a : H →L[ℂ] H)
      exact star_mul_self_nonneg _
    let L := τ.toLinearMap
    letI : IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) :=
      M.toStarSubalgebra.toSubalgebra.toSubmodule.closed_of_finiteDimensional
    letI : PartialOrder M.toStarSubalgebra := CStarAlgebra.spectralOrder _
    letI : StarOrderedRing M.toStarSubalgebra := CStarAlgebra.spectralOrderedRing _
    let σ := positiveLinearMapOfStarSquares L hpos
    exact ⟨M.toStarSubalgebra,inferInstance,inferInstance,inferInstance,hM,σ,P,h1,htr,hP,ht⟩

end SynchronousBinary.QuantumCorrelations
