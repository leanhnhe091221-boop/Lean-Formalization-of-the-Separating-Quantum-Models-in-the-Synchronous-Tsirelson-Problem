import SynchronousBinary.Tsirelson.SpectralConclusion
import SynchronousBinary.Tsirelson.PentagonalModes
import SynchronousBinary.Tsirelson.ContrastAssembly
import SynchronousBinary.Tsirelson.BandTransfer
import SynchronousBinary.Tsirelson.JointTransfer

/-! The spectral test and the reduction to the response of the finite chain. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open AppendixB Weighted
open scoped ComplexOrder
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem not_reflection_of_modes {ω : Fin 4 → ℝ} {v : Fin 4 → ℤ → ℝ}
    (h : CertifiedModes ω v) : ¬ Band.ReflectionTransfer (centralMatrix v) :=
  not_reflection_of_box (centralMatrix_symm v) (central_enclosure h.close)

theorem cycle_of_factor_tests (h : FactorFiveTests) (h5 : E 5) : C := by
  intro H _ _ _ M τ hu ht hf hn _
  exact Joint.objective_transfer M τ hu (tripleTest_of_all
    (all_of_factor_tests M τ hu ht hf h (h5.amplificationTest M τ hu ht hf hn)))
    (cycleObjective (fun _ : Fin 5 => 1))

theorem introduction_of_factor_tests (h : FactorFiveTests) :
    Dichotomy ∧ (E 5 → PentagonInfima) ∧ (PentagonInfima → ∀ n : ℕ, 1 ≤ n → E n) ∧
    RationalSeparation ∧ FiniteInfimumGap (cycleObjective (fun _ : Fin 5 => 1)) := by
  have hc : CycleReduction := ⟨cycle_of_factor_tests h, all_E_of_C⟩
  exact ⟨dichotomy_of_cycle_reduction hc,fun e => cycle_infima_iff.mp (hc.1 e),
    corollary_6_2,cycle_reduction_iff.mp hc⟩

theorem factor_tests_of_chain_response
    (hc : Band.ChainResponse (fun _ => Restricted.FaceTransfers)) :
    FactorFiveTests := by
  obtain ⟨ω,v,hv⟩ := certified_modes
  exact factor_tests_of_factor_cycle (factor_cycle_of_mixed_limits (central_enclosure hv.close)
    (Band.lemma_15_1 Restricted.face_rules hc hv.ordered hv.mode)
    (Dual.Clusters.shifted_identification _ (centralMatrix_symm v)))

end SynchronousBinary.Tsirelson
