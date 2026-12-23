import SynchronousBinary.Shared.Traces.FiniteVonNeumannRealizationDefinitions
import SynchronousBinary.Shared.Traces.TracialWordVonNeumannRealization

/-! Package the proved finite von Neumann construction without exposing its GNS implementation. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.TracialWords
open scoped ComplexOrder
variable {ι : Type*} (f : List ι → ℂ)

theorem exists_finite_realization (hf : IsTracialWordState f) : Nonempty (FiniteVonNeumannRealization f) := by
  have h := exists_vonNeumann_word_realization f hf
  rcases h with ⟨M,ν,P,h1,hcyc,hfaith,hnormal,hfinite,hP,hwords⟩
  exact ⟨{
    Hilbert := (gnsTrace f hf).GNS
    algebra := M
    trace := ν
    normalized := h1
    cyclic := hcyc
    faithful := hfaith
    normal := hnormal
    finite := hfinite
    projections := P
    isProjection := hP
    moments := hwords }⟩

end SynchronousBinary.TracialWords
