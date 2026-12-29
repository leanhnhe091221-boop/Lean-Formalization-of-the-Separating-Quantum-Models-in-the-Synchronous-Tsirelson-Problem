import SynchronousBinary.Tsirelson.ScalarMatrix
import SynchronousBinary.Tsirelson.ScalarSwap
import SynchronousBinary.Tsirelson.ScalarPowerSums

/-! ## Scalar partial traces in both model classes -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace

open Filter _root_.SynchronousBinary.Tsirelson.Word
variable {I : Type} {c : I → ℝ} {H η r : ℝ}
  [Fintype (Lower c H)] [Fintype (TopWord c H)] [Fintype I] [DecidableEq I]

theorem tracial_face (hc : ∀ i, 0 < c i) (hH : 0 < H) (hη : 0 < η)
    (hr : r * (Fintype.card (Lower c H) + η) = 1) (rp : 0 < r) :
    (∃ (N : Model) (P : Matrix (Option I) (Option I) N.A),
      Solution N (1-r) P ∧ costTrace N c P = target c H η r) ↔
    (∃ (N : Model) (Q : Matrix (TopWord c H) (TopWord c H) N.A), Solution N η Q) := by
  simpa only [Tracial,true_and] using
    minimizing_face tracial_corners tracial_amplifications hc hH hη hr rp

theorem matrix_limit_face {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (hc : ∀ i, 0 < c i) (hH : 0 < H) (hη : 0 < η)
    (hr : r * (Fintype.card (Lower c H) + η) = 1) (rp : 0 < r) :
    (∃ (N : MatrixState U) (P : Matrix (Option I) (Option I) N.A),
      Solution (ofMatrix N) (1-r) P ∧ costTrace (ofMatrix N) c P = target c H η r) ↔
    (∃ (N : MatrixState U) (Q : Matrix (TopWord c H) (TopWord c H) N.A),
      Solution (ofMatrix N) η Q) := by
  have h := minimizing_face (matrix_corners hU) (matrix_amplifications hU) hc hH hη hr rp
  constructor
  · rintro ⟨N,P,p,eq⟩
    obtain ⟨_,Q,⟨T,rfl⟩,q⟩ := h.mp ⟨ofMatrix N,P,⟨N,rfl⟩,p,eq⟩
    exact ⟨T,Q,q⟩
  · rintro ⟨N,Q,q⟩
    obtain ⟨_,P,⟨T,rfl⟩,p,eq⟩ := h.mpr ⟨ofMatrix N,Q,⟨N,rfl⟩,q⟩
    exact ⟨T,P,p,eq⟩

end SynchronousBinary.Tsirelson.ScalarTrace
