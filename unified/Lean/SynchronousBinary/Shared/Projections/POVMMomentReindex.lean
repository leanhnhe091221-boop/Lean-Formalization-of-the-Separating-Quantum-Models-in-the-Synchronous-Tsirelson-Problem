import SynchronousBinary.Shared.Projections.POVMMomentBounds

/-! Relabeling the outcomes of actual matrix POVMs and their moment closure. -/
noncomputable section
namespace SynchronousBinary
open MatrixAnalysis
open scoped MatrixOrder

theorem matrixPOVMRealizable_reindex {I J : Type*} [Fintype I] [Fintype J]
    (e : J ≃ I) (m : Moments I) (hm : MatrixPOVMRealizable m) :
    MatrixPOVMRealizable (fun i j => m (e i) (e j)) := by
  obtain ⟨d,hd,A,hA,hs,rfl⟩ := hm
  refine ⟨d,hd,(fun i => A (e i)),(fun i => hA (e i)),?_,rfl⟩
  rw [e.sum_comp,hs]

theorem matrixPOVMApproximable_reindex {I J : Type*} [Fintype I] [Fintype J]
    (e : J ≃ I) (m : Moments I) (hm : MatrixPOVMApproximable m) :
    MatrixPOVMApproximable (fun i j => m (e i) (e j)) := by
  apply matrixPOVMApproximable_iff.mpr
  intro ε hε
  obtain ⟨x,hx,he⟩ := matrixPOVMApproximable_iff.mp hm ε hε
  exact ⟨(fun i j => x (e i) (e j)),matrixPOVMRealizable_reindex e x hx,fun i j => he (e i) (e j)⟩

end SynchronousBinary
