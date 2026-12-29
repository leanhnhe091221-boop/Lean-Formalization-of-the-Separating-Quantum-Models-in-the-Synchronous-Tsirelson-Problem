import SynchronousBinary.Tsirelson.DualTransfer
import SynchronousBinary.Tsirelson.WeightedEven

/-! Lemma 16.2. Under the five strict signs, failure of C gives an actual
zero-sum gap against every matrix limit. The source is a finite von Neumann
algebra with faithful normal trace. We reduce to finite laws only for the
input cycle. The output tuple can have arbitrary bounded laws. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual
open MatrixAnalysis Filter VonNeumannProjection TracialUltrapower
open scoped ComplexOrder CStarAlgebra Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ)

theorem stair_steps (s : Weighted.Stair N.toStarSubalgebra) : FiniteSteps s.X := by
  refine ⟨s.n, s.base, s.jump, s.P, s.nonneg, s.proj, ?_, ?_⟩
  · exact fun i j hij => ((s.proj j).le_iff_mul_eq_right (s.proj i)).mpr (s.nested i j hij)
  · simp only [Weighted.Stair.X, Weighted.stairSum, staircase, Complex.coe_smul]

/-- A failed attained comparison has a uniform positive gap, by the
diagonal selection of §4.1 for the very same input laws. -/
theorem strict_cycle_gap (hτ : τ 1 = 1) (X : Ix → N.toStarSubalgebra)
    (h : ¬ Weighted.Feasible (Weighted.cycleObjective (fun _ : Ix => 1))
      (fun i k => (τ (X i ^ k)).re) (trCycle τ X)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (Y : Ix → Limit d),
      Matches τ X d hd Y → trCycle τ X + ε ≤ trCycle (matrixUltratrace d hd (hyperfilter ℕ)) Y := by
  by_contra bad
  let w := Weighted.cycleObjective (fun _ : Ix => 1)
  let K := ‖X‖ + 1
  let L (i : Ix) (k : ℕ) := (τ (X i ^ k)).re
  let e (m : ℕ) : ℝ := 1 / ((m:ℝ) + 1)
  have hK : 0 < K := by unfold K; positivity
  let _ : Nontrivial N.toStarSubalgebra :=
    ⟨0, 1, fun he => zero_ne_one ((map_zero τ).symm.trans ((congrArg τ he).trans hτ))⟩
  have hb (i : Ix) (k : ℕ) : L i k ≤ K ^ k := by
    have ht (x : N.toStarSubalgebra) : ‖τ x‖ ≤ ‖x‖ :=
      (norm_trace_le_traceTwoNorm τ hτ x).trans (traceTwoNorm_le τ hτ x)
    have hi : ‖X i‖ ≤ K := (norm_le_pi_norm X i).trans (by unfold K; linarith)
    exact (Complex.re_le_norm _).trans ((ht _).trans ((norm_pow_le _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) hi k)))
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply h
  refine Weighted.diagonal w K hK (fun _ => L) (fun m => trCycle τ X + e m)
    L (trCycle τ X) (fun _ i r => hb i (r+r)) ?_ (fun _ _ => tendsto_const_nhds) ?_
  · intro m
    by_contra hbad
    refine bad ⟨e m, by unfold e; positivity, ?_⟩
    intro d hd Y hm
    by_contra! hlt
    apply hbad
    refine ⟨d, hd, Y, hm.1, hm.2, ?_⟩
    simp only [Weighted.value, w, Weighted.cycleObjective, ContinuousMap.coe_mk, one_mul]
    exact hlt.le
  · simpa only [add_zero] using he.const_add (trCycle τ X)

def ZeroSumGap (M : Coeff) : Prop :=
  ∃ (Z : Ix → N.toStarSubalgebra) (η : ℝ), (∀ i, IsSelfAdjoint (Z i)) ∧ (∑ i, Z i) = 0 ∧
    0 < η ∧ ∀ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (Z' : Ix → Limit d),
      Matches τ Z d hd Z' → (∑ i, Z' i) = 0 →
      trScore τ M Z + η ≤ trScore (matrixUltratrace d hd (hyperfilter ℕ)) M Z'

theorem transfer_of_no_gap (hτ : τ 1 = 1) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (M : Coeff) (sym : ∀ i j, M i j = M j i) (signs : ∀ i, diff M i (i+2) < 0)
    (no_gap : ¬ ZeroSumGap N τ M) :
    Weighted.Transfers τ.toLinearMap (fun _ : Ix => 1) := by
  apply (Weighted.finite_tests_iff N τ hτ (Weighted.cycleObjective (fun _ : Ix => 1))).mpr
  intro s
  let X (i : Ix) := (s i).X
  by_contra hbad
  have fail : ¬ Weighted.Feasible (Weighted.cycleObjective (fun _ : Ix => 1))
      (fun i k => (τ (X i ^ k)).re) (trCycle τ X) := by
    have he : Weighted.value τ.toLinearMap (Weighted.cycleObjective (fun _ : Ix => 1)) X =
        trCycle τ X := by
      simp only [Weighted.value, Weighted.cycleObjective, ContinuousMap.coe_mk, one_mul, trCycle]
      rfl
    rw [← he]
    exact hbad
  obtain ⟨η, hη, gap⟩ := strict_cycle_gap N τ hτ X fail
  obtain ⟨Z, hz, h0, hpos, hg⟩ := matrix_limit_gap τ hτ ht M sym signs X
    (fun i => (s i).X_sa) (fun i => stair_steps N (s i)) hη gap
  exact no_gap ⟨Z, 2 * η, hz, h0, hpos, hg⟩

/-- Lemma 16.2 for every symmetric M satisfying the five inequalities
in Lemma 16.1, with no hypothesis on any auxiliary coupling or extension. -/
theorem inverse_cycle_gap (M : Coeff) (sym : ∀ i j, M i j = M j i)
    (signs : ∀ i, diff M i (i+2) < 0) (hfail : ¬ C) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
      τ 1 = 1 ∧ (∀ a b, τ (a*b) = τ (b*a)) ∧ (∀ a, τ (star a*a) = 0 → a = 0) ∧
      NormalOnPositive N τ ∧ (∀ V, star V * V = (1 : N.toStarSubalgebra) → V * star V = 1) ∧
      ZeroSumGap N τ M := by
  by_contra h
  apply hfail
  intro H _ _ _ N τ hτ ht hf hn hfin
  apply transfer_of_no_gap N τ hτ ht M sym signs
  exact fun hg => h ⟨H, inferInstance, inferInstance, inferInstance, N, τ, hτ, ht, hf, hn, hfin, hg⟩

end SynchronousBinary.Tsirelson.Dual

namespace SynchronousBinary.Tsirelson
open scoped ComplexOrder

/-- Expanded statement of Lemma 16.2 for the unrestricted tracial model.
The five strict inequalities are the output required from Lemma 16.1. -/
theorem lemma_16_2 (M : Fin 5 → Fin 5 → ℝ) (sym : ∀ i j, M i j = M j i)
    (signs : ∀ i, Dual.diff M i (i+2) < 0) (hfail : ¬ C) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
      τ 1 = 1 ∧ (∀ a b, τ (a*b) = τ (b*a)) ∧ (∀ a, τ (star a*a) = 0 → a = 0) ∧
      VonNeumannProjection.NormalOnPositive N τ ∧
      (∀ V, star V * V = (1 : N.toStarSubalgebra) → V * star V = 1) ∧
      ∃ (Z : Fin 5 → N.toStarSubalgebra) (η : ℝ),
        (∀ i, IsSelfAdjoint (Z i)) ∧ (∑ i, Z i) = 0 ∧ 0 < η ∧
        ∀ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (Z' : Fin 5 → Dual.Limit d),
          Dual.Matches τ Z d hd Z' → (∑ i, Z' i) = 0 →
          Dual.trScore τ M Z + η ≤
            Dual.trScore (MatrixAnalysis.matrixUltratrace d hd (Filter.hyperfilter ℕ)) M Z' :=
  Dual.inverse_cycle_gap M sym signs hfail

end SynchronousBinary.Tsirelson
