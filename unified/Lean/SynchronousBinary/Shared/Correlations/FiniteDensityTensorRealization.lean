import SynchronousBinary.Shared.Correlations.FiniteDensityFromTensor
import SynchronousBinary.Shared.Correlations.TensorMatrixPurification
import SynchronousBinary.Matrix.Estimates.MatrixTensorRealization

/-! Exact finite synchronous strategies are precisely central positive-density projection models. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open GrowthAnalysis CommutingStrategy
open scoped TensorProduct MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ι : Type*}

lemma outcome_commute_density {d : ℕ} (ρ P : Matrix (Fin d) (Fin d) ℂ)
    (hP : Commute P ρ) (a : Bool) : Commute (outcome P a) ρ := by
  cases a
  · exact (Commute.one_left ρ).sub_left hP
  · exact hP

theorem exists_density_tensor_realization {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : 0≤ρ) (htr : ρ.trace=1) (P : ι → Matrix (Fin d) (Fin d) ℂ)
    (hP : ∀ i, IsStarProjection (P i)) (hc : ∀ i, Commute (P i) ρ) :
    ∃ (E F : ι → LocalSpace d →L[ℂ] LocalSpace d) (ψ : BipartiteSpace d d),
      (∀ i, IsStarProjection (E i)) ∧ (∀ i, IsStarProjection (F i)) ∧ ‖ψ‖=1 ∧
      ∀ i j a b, inner ℂ ψ (TensorProduct.mapL (outcome (E i) a) (outcome (F j) b) ψ)=
        (outcome (P i) a*outcome (P j) b*ρ).trace := by
  refine ⟨fun i => matrixOperator (P i).transpose,fun i => matrixOperator (P i),densityTensor ρ,
    (fun i => matrixOperator_projection _ (transpose_projection _ (hP i))),
    (fun i => matrixOperator_projection _ (hP i)),densityTensor_norm ρ hρ htr,?_⟩
  intro i j a b
  rw [matrixOperator_outcome,matrixOperator_outcome,transpose_outcome]
  exact densityTensor_expectation ρ _ _ hρ (outcome_commute_density ρ (P i) (hc i) a)
    (outcome_commute_density ρ (P j) (hc j) b)

theorem finiteDensity_finiteTensor {p : Table ι} (hp : FiniteDensityRealizable p) :
    FiniteTensorRealizable p ∧ (∀ i a b, a≠b → p i i a b=0) := by
  rcases hp with ⟨d,hd,ρ,hρ,htr,P,hP,hc,hp⟩
  have h := exists_density_tensor_realization ρ hρ htr P hP hc
  rcases h with ⟨E,F,ψ,hE,hF,hψ,ht⟩
  constructor
  · refine ⟨d,d,hd,hd,E,F,ψ,hE,hF,hψ,?_⟩
    funext i j a b
    exact (congrArg Complex.re (ht i j a b)).trans (hp i j a b).symm
  · intro i a b hab
    rw [hp]
    cases a <;> cases b <;> simp_all [outcome,mul_sub,sub_mul,(hP i).isIdempotentElem.eq]

theorem finiteTensor_synchronous_iff_density (p : Table ι) :
    (FiniteTensorRealizable p ∧ ∀ i a b, a≠b → p i i a b=0) ↔ FiniteDensityRealizable p := by
  exact ⟨fun h => finiteTensor_density_realizable h.1 h.2,finiteDensity_finiteTensor⟩

end SynchronousBinary.QuantumCorrelations
