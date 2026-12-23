import SynchronousBinary.Shared.Traces.TracialGNSPositiveNormality
import SynchronousBinary.Shared.Traces.FiniteTracialMomentVonNeumann

/-! Finite tracial moments have faithful finite-dimensional von Neumann models
with normality stated for all directed positive operator suprema. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open scoped ComplexOrder
variable {ι : Type*}

theorem finiteTracial_iff_normal_faithful_vonNeumann (m : Moments ι) :
    FiniteTracialRealizable m ↔
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
        ∃ (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (P : ι → M.toStarSubalgebra),
          FiniteDimensional ℂ H ∧ FiniteDimensional ℂ M.toStarSubalgebra ∧
          τ 1=1 ∧ (∀ a b, τ (a*b)=τ (b*a)) ∧
          (∀ a, τ (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnPositive M τ ∧
          (∀ i, IsStarProjection (P i)) ∧ ∀ i j, m i j=(τ (P i*P j)).re := by
  constructor
  · rintro ⟨A,hA,hO,hS,hD,τ,P,h1,htr,hP,ht⟩
    have h := TracialGNS.exists_normal_finite_vonNeumann_extension τ htr
    rcases h with ⟨M,ν,π,hν1,hcyc,hfaith,hnormal,_,_,hpres,_,hfinite⟩
    refine ⟨τ.GNS,inferInstance,inferInstance,inferInstance,M,ν,(fun i => π (P i)),
      (hfinite hD).1,(hfinite hD).2,hν1.trans h1,hcyc,hfaith,hnormal,
      (fun i => (hP i).map π),?_⟩
    intro i j
    rw [←map_mul,hpres]
    exact ht i j
  · rintro ⟨H,hN,hI,hC,M,τ,P,hH,hM,h1,htr,hfaith,hnormal,hP,ht⟩
    exact (finiteTracial_iff_faithful_vonNeumann m).mpr
      ⟨H,hN,hI,hC,M,τ,P,hH,hM,h1,htr,hfaith,
        VonNeumannProjection.positive_normality_implies_projection_normality M τ hnormal,hP,ht⟩

end SynchronousBinary.QuantumCorrelations
