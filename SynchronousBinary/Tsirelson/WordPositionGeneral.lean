import SynchronousBinary.Tsirelson.WordPositionTransfer
import SynchronousBinary.Tsirelson.FactorImplications

/-! Under E₅, every normalized trial trace passes the amplification tests. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Force
open Finset Filter ScalarTrace MatrixAnalysis
open Six.Front.DoubleLimit (U flatU flatU_atTop)
open scoped ComplexOrder Topology
open Threshold.Physical

/-- Section 10.4 with the unrestricted tracial class used in the paper. -/
theorem position_transfer_general (hE : E 5) {R : Phys} (hR : Lines R) :
    Threshold.PositionTransfer (Threshold.Physical.C R) (t R) := by
  intro m _ _ _ h₂ h₃ w f hf η hη hη' X r hs hz
  exact position_transfer_tested hR h₂ h₃ (w := w) hf hη hη' r
    (hE.amplificationTest r.algebra r.trace r.normalized r.cyclic r.faithful r.normal) hs hz

end SynchronousBinary.Tsirelson.Word.Force
