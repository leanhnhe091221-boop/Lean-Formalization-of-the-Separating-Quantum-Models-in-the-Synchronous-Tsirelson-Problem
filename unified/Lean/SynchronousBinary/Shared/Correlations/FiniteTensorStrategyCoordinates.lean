import SynchronousBinary.Shared.Correlations.FiniteTensorCoordinates
import SynchronousBinary.Definitions.FiniteTensorStrategy

/-! Arbitrary finite-dimensional local Hilbert spaces yield the same quantum table model
as the explicit Euclidean coordinates in FiniteTensorRealizable. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open GrowthAnalysis CommutingStrategy
open scoped TensorProduct

theorem finiteTensorRealizable_of_strategy {ι H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [CompleteSpace K]
    (E : ι → H →L[ℂ] H) (F : ι → K →L[ℂ] K) (ψ : H ⊗[ℂ] K)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i)) (hψ : ‖ψ‖=1) :
    FiniteTensorRealizable (fun i j a b =>
      (inner ℂ ψ (TensorProduct.mapL (outcome (E i) a) (outcome (F j) b) ψ)).re) := by
  let e := (stdOrthonormalBasis ℂ H).repr
  let f := (stdOrthonormalBasis ℂ K).repr
  let V := TensorProduct.mapIsometry e.toLinearIsometry f.toLinearIsometry
  have hd := tensor_unit_finrank_pos ψ hψ
  refine ⟨Module.finrank ℂ H,Module.finrank ℂ K,hd.1,hd.2,
    (fun i => e.conjStarAlgEquiv (E i)),(fun i => f.conjStarAlgEquiv (F i)),V ψ,
    (fun i => (hE i).map e.conjStarAlgEquiv),(fun i => (hF i).map f.conjStarAlgEquiv),
    (V.norm_map ψ).trans hψ,?_⟩
  funext i j a b
  have he : outcome (e.conjStarAlgEquiv (E i)) a=e.conjStarAlgEquiv (outcome (E i) a) := by
    cases a <;> simp [outcome,map_sub]
  have hf : outcome (f.conjStarAlgEquiv (F j)) b=f.conjStarAlgEquiv (outcome (F j) b) := by
    cases b <;> simp [outcome,map_sub]
  unfold tensorTable
  rw [he,hf,tensor_conjugate_apply e f]
  exact congrArg Complex.re (V.inner_map_map ψ _)

end SynchronousBinary.QuantumCorrelations
