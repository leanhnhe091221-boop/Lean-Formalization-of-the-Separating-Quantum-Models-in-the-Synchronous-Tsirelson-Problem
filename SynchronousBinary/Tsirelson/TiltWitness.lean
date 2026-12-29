import SynchronousBinary.Tsirelson.TiltState
import SynchronousBinary.Tsirelson.TiltMeasurements

/-! The first inclusion of Corollary 7.6, with an actual spatial strategy
on the completed tensor product and no finite-dimensional realization. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
namespace SynchronousBinary.Tsirelson.Binary
open GrowthAnalysis QuantumCorrelations CommutingStrategy
open scoped TensorProduct ComplexOrder InnerProductSpace
variable {ι : Type}
open Tilt Tilt.Chain

theorem spatial_witness : ∃ p ∈ Qs (Fin 4), p ∉ Q (Fin 4) := by
  obtain ⟨x,hx,hs⟩ := success
  refine ⟨spatialTable Tilt.Chain.E Tilt.Chain.F x,⟨V,V,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,Tilt.Chain.E,Tilt.Chain.F,x,projE,projF,hx,rfl⟩,?_⟩
  rw [spatial_eq]
  apply not_finite _ _ _ (fun i => (projE i).map (onA V))
    (fun j => (projF j).map (onB V)) (fun _ _ => across _ _) hx
  rw [a_local,u_local,z_local,w_local]
  exact hs

theorem finite_strict_spatial : Q (Fin 4) ⊂ Qs (Fin 4) := by
  obtain ⟨p,hp,hn⟩ := spatial_witness
  exact ⟨q_subset_qs,fun h => hn (h hp)⟩

end SynchronousBinary.Tsirelson.Binary
