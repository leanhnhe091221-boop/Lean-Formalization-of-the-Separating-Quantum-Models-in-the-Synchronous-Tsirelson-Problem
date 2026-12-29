import SynchronousBinary.Tsirelson.SplitAssemblyAlign
import SynchronousBinary.Tsirelson.SplitStability

/-! The pentagonal instance of the splitting lemma (v2 Theorem 5.1),
and the cycle obstruction obtained by applying the recovery theorem. -/

namespace SynchronousBinary.Tsirelson

theorem Split.Cycle.frame_correction : Split.FrameCorrection Split.Cycle.M 1
    Split.Cycle.x Split.Cycle.y := by
  intro R
  simpa only [Pi.one_apply,Complex.ofReal_one,one_smul] using Split.cycle_correct R

theorem pentagon_splitting : PentagonSplitting :=
  Split.Cycle.frame.transfer_of_correction Split.Cycle.frame_correction

theorem theorem_5_1_v2 (h : C) : PairComparison := comparison_of_cycle pentagon_splitting h

theorem all_E_of_C (h : C) (n : ℕ) (hn : 0 < n) : E n :=
  all_E_of_cycle pentagon_splitting h n hn

theorem not_C : ¬ C := not_cycle_of_splitting pentagon_splitting

end SynchronousBinary.Tsirelson
