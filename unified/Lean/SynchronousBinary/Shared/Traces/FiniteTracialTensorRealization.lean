import SynchronousBinary.Shared.Traces.FiniteTracialMatrixRepresentation
import SynchronousBinary.Shared.Correlations.FiniteSynchronousFaithfulRealization

/-! Arbitrary finite-dimensional tracial C-star models give finite tensor strategies.
The GNS quotient removes null trace directions; central density purification handles
all trace weights without restricting to a full matrix algebra or a uniform trace. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open CommutingStrategy
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [FiniteDimensional ℂ A]

theorem finite_tracial_matrix_representation (τ : A →ₚ[ℂ] ℂ)
    (hτ : τ 1=1) (htr : ∀ a b, τ (a*b)=τ (b*a)) :
    ∃ (d : ℕ), 0<d ∧ ∃ (π : A →⋆ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
      (ρ : Matrix (Fin d) (Fin d) ℂ),
      0≤ρ ∧ ρ.trace=1 ∧ (∀ a, Commute (π a) ρ) ∧ ∀ a, (π a*ρ).trace=τ a := by
  have h := TracialGNS.exists_finiteDimensional_faithful_extension τ htr
  rcases h with ⟨M,ν,π,_,hM,h1,hcyc,hfaith,_,hpres⟩
  letI := hM
  have hpos (a : M.toStarSubalgebra) : 0≤ν (star a*a) := by
    apply ν.map_nonneg
    change 0≤star (a : τ.GNS →L[ℂ] τ.GNS)*(a : τ.GNS →L[ℂ] τ.GNS)
    exact star_mul_self_nonneg _
  let L := ν.toLinearMap
  letI : IsClosed (M.toStarSubalgebra : Set (τ.GNS →L[ℂ] τ.GNS)) :=
    M.toStarSubalgebra.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  letI : PartialOrder M.toStarSubalgebra := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing M.toStarSubalgebra := CStarAlgebra.spectralOrderedRing _
  let σ := positiveLinearMapOfStarSquares L hpos
  have h := finite_faithful_tracial_matrix_representation σ (h1.trans hτ) hcyc hfaith
  rcases h with ⟨d,hd,φ,ρ,_,hρ,hρ1,hc,ht⟩
  exact ⟨d,hd,φ.comp π,ρ,hρ,hρ1,(fun a => hc (π a)),
    (fun a => (ht (π a)).trans (hpres a))⟩

theorem finite_tracial_finiteTensor {ι : Type*} (τ : A →ₚ[ℂ] ℂ)
    (hτ : τ 1=1) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (P : ι → A) (hP : ∀ i, IsStarProjection (P i)) :
    FiniteTensorRealizable (fun i j a b => (τ (outcome (P i) a*outcome (P j) b)).re) ∧
      (∀ i a b, a≠b → (τ (outcome (P i) a*outcome (P i) b)).re=0) := by
  obtain ⟨d,hd,π,ρ,hρ,hρ1,hc,ht⟩ := finite_tracial_matrix_representation τ hτ htr
  apply finiteDensity_finiteTensor
  refine ⟨d,hd,ρ,hρ,hρ1,(fun i => π (P i)),(fun i => (hP i).map π),
    (fun i => hc (P i)),?_⟩
  intro i j a b
  have he : outcome (π (P i)) a=π (outcome (P i) a) := by
    cases a <;> simp [outcome,map_sub]
  have hf : outcome (π (P j)) b=π (outcome (P j) b) := by
    cases b <;> simp [outcome,map_sub]
  rw [he,hf,←map_mul,ht]

theorem finiteTensor_synchronous_iff_finite_tracial {ι : Type*} (p : Table ι) :
    (FiniteTensorRealizable p ∧ ∀ i a b, a≠b → p i i a b=0) ↔
      ∃ (B : Type) (_ : CStarAlgebra B) (_ : PartialOrder B) (_ : StarOrderedRing B)
        (_ : FiniteDimensional ℂ B) (τ : B →ₚ[ℂ] ℂ) (P : ι → B),
        τ 1=1 ∧ (∀ a b, τ (a*b)=τ (b*a)) ∧ (∀ i, IsStarProjection (P i)) ∧
        ∀ i j a b, p i j a b=(τ (outcome (P i) a*outcome (P j) b)).re := by
  constructor
  · rintro ⟨hp,hs⟩
    have h := finiteTensor_synchronous_faithful_realization hp hs
    rcases h with ⟨H,hN,hI,hC,M,ν,P,_,hM,h1,hcyc,_,_,hP,ht⟩
    letI := hM
    have hpos (a : M.toStarSubalgebra) : 0≤ν (star a*a) := by
      apply ν.map_nonneg
      change 0≤star (a : H →L[ℂ] H)*(a : H →L[ℂ] H)
      exact star_mul_self_nonneg _
    let L := ν.toLinearMap
    letI : IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) :=
      M.toStarSubalgebra.toSubalgebra.toSubmodule.closed_of_finiteDimensional
    letI : PartialOrder M.toStarSubalgebra := CStarAlgebra.spectralOrder _
    letI : StarOrderedRing M.toStarSubalgebra := CStarAlgebra.spectralOrderedRing _
    let σ := positiveLinearMapOfStarSquares L hpos
    exact ⟨M.toStarSubalgebra,inferInstance,inferInstance,inferInstance,hM,σ,P,h1,hcyc,hP,ht⟩
  · rintro ⟨B,hB,hO,hS,hD,τ,P,h1,hcyc,hP,ht⟩
    have hp : p=fun i j a b => (τ (outcome (P i) a*outcome (P j) b)).re :=
      funext fun i => funext fun j => funext fun a => funext fun b => ht i j a b
    rw [hp]
    exact finite_tracial_finiteTensor τ h1 hcyc P hP

end SynchronousBinary.QuantumCorrelations
