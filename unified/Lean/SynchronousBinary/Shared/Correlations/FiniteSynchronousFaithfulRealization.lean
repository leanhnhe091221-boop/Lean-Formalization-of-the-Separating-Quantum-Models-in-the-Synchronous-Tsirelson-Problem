import SynchronousBinary.Shared.Correlations.FiniteFaithfulMatrixTrace

/-! Every finite synchronous tensor strategy has a faithful finite-dimensional von Neumann trace model. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open CommutingStrategy
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {ι : Type*}

theorem finiteTensor_synchronous_faithful_realization {p : Table ι} (hp : FiniteTensorRealizable p)
    (hs : ∀ i a b, a≠b → p i i a b=0) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      ∃ (M : VonNeumannAlgebra H) (ν : M.toStarSubalgebra →ₚ[ℂ] ℂ) (P : ι → M.toStarSubalgebra),
        FiniteDimensional ℂ H ∧ FiniteDimensional ℂ M.toStarSubalgebra ∧
        ν 1=1 ∧ (∀ X Y, ν (X*Y)=ν (Y*X)) ∧
        (∀ X, ν (star X*X)=0 → X=0) ∧ VonNeumannProjection.NormalOnProjections M ν ∧
        (∀ i, IsStarProjection (P i)) ∧
        ∀ i j a b, p i j a b=(ν (outcome (P i) a*outcome (P j) b)).re := by
  have h := finiteTensor_synchronous_tracial_algebra hp hs
  rcases h with ⟨d,_,S,_,hS,τ,P,hτ,htr,hP,ht⟩
  have h := finite_matrix_trace_faithful_extension S hS τ htr
  rcases h with ⟨H,hN,hI,hC,M,ν,π,hH,hM,h1,hcyc,hfaith,hnormal,hpres⟩
  refine ⟨H,hN,hI,hC,M,ν,(fun i => π (P i)),hH,hM,h1.trans hτ,hcyc,hfaith,hnormal,
    (fun i => (hP i).map π),?_⟩
  intro i j a b
  have he : outcome (π (P i)) a=π (outcome (P i) a) := by
    cases a <;> simp [outcome,map_sub]
  have hf : outcome (π (P j)) b=π (outcome (P j) b) := by
    cases b <;> simp [outcome,map_sub]
  rw [he,hf,←map_mul,hpres]
  exact ht i j a b

end SynchronousBinary.QuantumCorrelations
