import SynchronousBinary.Tsirelson.Reduction
import SynchronousBinary.Tsirelson.WeightedInfimumApplications
import SynchronousBinary.Tsirelson.SplitAlignment
import SynchronousBinary.Tsirelson.RecoveryPOVM

/-! The statements in the introduction with the two infima written using
sInf, and an exact description of the remaining hypotheses. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open Weighted QuantumCorrelations
open scoped ComplexOrder

def RationalSeparation : Prop :=
  ∃ (c : UpperEntry (Fin 5) → ℚ) (δ : ℚ) (m : Moments (Fin 5)), 0 < δ ∧
    m ∈ D 5 ∧ IsMaxOn (rationalScore c) (D 5) m ∧
    sSup (rationalScore c '' {a : Moments (Fin 5) | MatrixRealizable a}) + (δ : ℝ) ≤
      rationalScore c m

theorem rational_separation_iff : RationalSeparation ↔ ¬ E 5 := by
  constructor
  · rintro ⟨c,δ,m,hδ,hm,hmax,hsep⟩ h
    let A := {a : Moments (Fin 5) | MatrixRealizable a}
    have hb : BddAbove (rationalScore c '' A) := by
      refine ⟨rationalScore c m, ?_⟩
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨r,_⟩ := matrix_in_finite hx
      exact hmax (show x ∈ D 5 from ⟨r⟩)
    have hc : IsClosed {a | rationalScore c a ≤ sSup (rationalScore c '' A)} :=
      isClosed_le (rationalScore c).continuous continuous_const
    have hh : A ⊆ {a | rationalScore c a ≤ sSup (rationalScore c '' A)} :=
      fun a ha => le_csSup hb (Set.mem_image_of_mem _ ha)
    have he : rationalScore c m ≤ sSup (rationalScore c '' A) :=
      closure_minimal hh hc ((matrixApproximable_iff_mem_closure _).mp (h m hm))
    exact (not_lt_of_ge he) ((lt_add_of_pos_right _ (show (0:ℝ) < δ by exact_mod_cast hδ)).trans_le hsep)
  · intro h
    obtain ⟨m,hm,hn⟩ := witness_of_not_E h
    exact rational_five_gap hm hn

theorem dichotomy_iff_rational_separation : Dichotomy ↔ RationalSeparation :=
  dichotomy_iff_not_E_five.trans rational_separation_iff.symm

def PentagonInfima : Prop := SameInfima (cycleObjective (fun _ : Fin 5 => 1))

theorem cycle_infima_iff : C ↔ PentagonInfima :=
  cycle_infimum_iff (fun _ : Fin 5 => 1)

theorem five_gap_iff :
    FiniteInfimumGap (cycleObjective (fun _ : Fin 5 => 1)) ↔ ¬ C := by
  rw [cycle_infima_iff, PentagonInfima, same_infima_iff, not_not]

theorem cycle_reduction_iff :
    CycleReduction ↔ RationalSeparation ∧ FiniteInfimumGap (cycleObjective (fun _ : Fin 5 => 1)) := by
  rw [rational_separation_iff, five_gap_iff]
  exact ⟨fun h => ⟨no_five_of_reduction h,fun c => not_E_six (h.2 c 6 (by decide))⟩,
    fun h => ⟨fun e => (h.1 e).elim,fun c => (h.2 c).elim⟩⟩

/-- The transfer of the five-cycle to the doubled pentagon suffices
for the strict inequality of infima, without the reverse implication. -/
theorem pentagon_gap_of_alignment
    (ha : Split.FrameAlignment Split.Cycle.M 1 Split.Cycle.x Split.Cycle.y) :
    FiniteInfimumGap (cycleObjective (fun _ : Fin 5 => 1)) :=
  five_cycle_infimum_gap_of_splitting (Split.pentagon_of_alignment ha)

theorem introduction_of_estimates {K : Moments (Fin 4)}
    (ha : Split.FrameAlignment Split.Cycle.M 1 Split.Cycle.x Split.Cycle.y)
    (hc : CentralEnclosure K) (hr : E 5 → ResponseLimits K) (hv : ClusterVariation K) :
    Dichotomy ∧ (E 5 → PentagonInfima) ∧ (PentagonInfima → ∀ n : ℕ, 1 ≤ n → E n) ∧
    RationalSeparation ∧ FiniteInfimumGap (cycleObjective (fun _ : Fin 5 => 1)) := by
  have h := reduction_of_estimates (Split.Cycle.frame.corner_of_alignment ha) hc hr hv
  exact ⟨dichotomy_of_cycle_reduction h,fun e => cycle_infima_iff.mp (h.1 e),
    fun q => h.2 (cycle_infima_iff.mpr q),cycle_reduction_iff.mp h⟩

end SynchronousBinary.Tsirelson
