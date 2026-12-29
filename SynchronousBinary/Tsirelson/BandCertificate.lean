import SynchronousBinary.Tsirelson.BandTransfer
import SynchronousBinary.Tsirelson.AppendixBModes
import SynchronousBinary.Tsirelson.PentagonalCriterion

/-! Use the four actual certified infinite modes as common witnesses for
the central enclosure and the mixed-label construction. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band

theorem certified_transfer :
    ∃ C : Moments (Fin 4), CentralEnclosure C ∧ (∀ i j, C i j = C j i) ∧
      (∀ F : Predicate, FaceRules F → ChainResponse F → MixedLimits F C) ∧
      (ChainResponse (fun _ => Response.FaceTransfers) → ResponseLimits C) := by
  obtain ⟨ω,u,hω,hu,_,ht⟩ := AppendixB.central_modes
  exact ⟨AppendixB.centralMatrix u,AppendixB.central_enclosure ht,
    AppendixB.centralMatrix_symm u,fun _ hf hc => lemma_15_1 hf hc hω hu,
    fun hc => lemma_15_1 universalRules hc hω hu⟩

end SynchronousBinary.Tsirelson.Band

