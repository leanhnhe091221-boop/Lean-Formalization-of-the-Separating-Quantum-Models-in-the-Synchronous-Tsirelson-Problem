import SynchronousBinary.Tsirelson.WeightedGap
import SynchronousBinary.Tsirelson.RecoveryCycle
import SynchronousBinary.Tsirelson.Four

/-! Score (5.1) and the cycle have distinct comparison properties. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open Weighted MatrixAnalysis Filter
open scoped ComplexOrder

def pairObjective (t : ℝ) : Objective 5 :=
  ⟨fun m =>
      m 3 3 - m 3 1 - m 1 3 + m 1 1 - t * (m 3 0 - m 1 0 + m 0 3 - m 0 1)
      + m 4 4 - m 4 2 - m 2 4 + m 2 2 + t * (m 4 0 - m 2 0 + m 0 4 - m 0 2)
      + 2 * t^2 * m 0 0 - 2 * (Split.Cycle.φ⁻¹)^3 * m 1 2, by fun_prop⟩

theorem pairObjective_eq {A : Type*} [Ring A] [Algebra ℂ A] (τ : A →ₗ[ℂ] ℂ)
    (t : ℝ) (X : Fin 5 → A) :
    value τ (pairObjective t) X = Split.PairScore τ t X := by
  simp only [value, pairObjective, ContinuousMap.coe_mk, Split.PairScore, pow_two, add_mul,
    mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, map_add, map_sub,
    map_smul, smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]
  ring

/-- A finite-law obstruction for some positive parameter in (5.1). -/
theorem pair_finite_gap : ∃ t : ℝ, 0 < t ∧ HasFiniteGap (pairObjective t) := by
  by_contra! h
  apply not_pair_comparison
  intro t ht H _ _ _ N τ h1 htr hf hno hfin X hx
  have htrans : ObjectiveTransfer N τ (pairObjective t) :=
    of_not_not fun hn => h t ht (finite_gap N τ h1 htr hf hno hfin _ hn)
  obtain ⟨d,hd,Y,hY,hl,hc⟩ := htrans X hx
  rw [pairObjective_eq, pairObjective_eq] at hc
  exact ⟨d,hd,Y,hY,hl,hc⟩

theorem five_cycle_gap_of_splitting (hs : PentagonSplitting) :
    HasFiniteGap (cycleObjective (fun _ : Fin 5 => 1)) :=
  (cycle_gap_iff _).mp (not_cycle_of_splitting hs)

theorem reduction_of_split_and_transfer (hs : PentagonSplitting) (hc : E 5 → C) :
    CycleReduction := ⟨hc,all_E_of_cycle hs⟩

theorem dichotomy_of_split_and_transfer (hs : PentagonSplitting) (hc : E 5 → C) :
    Dichotomy :=
  dichotomy_of_cycle_reduction (reduction_of_split_and_transfer hs hc)

theorem corollary_1_5_of_split_and_transfer (hs : PentagonSplitting) (hc : E 5 → C) :
    (∃ (c : UpperEntry (Fin 5) → ℚ) (δ : ℚ) (m : Moments (Fin 5)), 0 < δ ∧
      m ∈ D 5 ∧ IsMaxOn (rationalScore c) (D 5) m ∧
      sSup (rationalScore c '' {a : Moments (Fin 5) | MatrixRealizable a}) + (δ : ℝ) ≤
        rationalScore c m) ∧ HasFiniteGap (cycleObjective (fun _ : Fin 5 => 1)) :=
  ⟨rational_gap_of_reduction (reduction_of_split_and_transfer hs hc), five_cycle_gap_of_splitting hs⟩

end SynchronousBinary.Tsirelson
