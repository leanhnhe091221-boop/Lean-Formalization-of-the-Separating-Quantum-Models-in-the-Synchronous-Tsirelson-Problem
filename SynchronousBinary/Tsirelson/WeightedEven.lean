import SynchronousBinary.Tsirelson.WeightedCorollary
import SynchronousBinary.Tsirelson.WeightedDiagonal
import SynchronousBinary.Tsirelson.SmallSpectral
import SynchronousBinary.TracialSequenceTrace

/-! Section 4.1 for quadratic objectives and Section 18.1 for arbitrary bounded laws on even
cycles. Norm approximation takes place in the given von Neumann algebra.
A single diagonal choice restores the limiting laws in the matrix model. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted
open Filter VonNeumannOrder TracialUltrapower
open scoped ComplexOrder Topology CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ)

theorem stair_bound (s : Stair N.toStarSubalgebra) :
    ‖s.X‖ ≤ |s.base| + ∑ i, s.jump i := by
  refine (norm_add_le ..).trans (add_le_add ?_ ((norm_sum_le ..).trans ?_))
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (IsStarProjection.norm_le _ (IsStarProjection.one _))
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (s.nonneg _)]
    exact mul_le_of_le_one_right (s.nonneg _) (IsStarProjection.norm_le _ (s.proj _))

def ObjectiveTransfer (w : Objective n) : Prop :=
  ∀ X : Fin n → N.toStarSubalgebra, (∀ i, IsSelfAdjoint (X i)) →
    Feasible w (fun i k => (τ ((X i)^k)).re) (value τ.toLinearMap w X)

def StairTransfer (w : Objective n) : Prop :=
  ∀ s : Fin n → Stair N.toStarSubalgebra,
    Feasible w (fun i k => (τ ((s i).X ^ k)).re) (value τ.toLinearMap w (fun i => (s i).X))

/-- Lemma 4.1 for arbitrary continuous functions of pairings. The finite tests need only
finite nested projection families with real jumps. -/
theorem finite_tests_iff (h₁ : τ 1 = 1) (w : Objective n) :
    ObjectiveTransfer N τ w ↔ StairTransfer N τ w := by
  constructor
  · intro h s
    exact h (fun i => (s i).X) (fun i => (s i).X_sa)
  intro h X hx
  choose s hs hb using fun i => stair_approximation N (hx i)
  let K := 3 * (‖X‖ + 1)
  have hK : 0 < K := by unfold K; positivity
  have hb' (m i) : ‖(s i m).X‖ ≤ K := by
    have hi : ‖X i‖ ≤ ‖X‖ := norm_le_pi_norm X i
    exact ((stair_bound _ _).trans (hb i m)).trans (by unfold K; linarith)
  have ht (x : N.toStarSubalgebra) : ‖τ x‖ ≤ ‖x‖ :=
    (norm_trace_le_traceTwoNorm τ h₁ x).trans (traceTwoNorm_le τ h₁ x)
  have hcont : Continuous τ.toLinearMap := (τ.toLinearMap.mkContinuous 1
    (fun x => by rw [one_mul]; exact ht x)).continuous
  let _ : Nontrivial N.toStarSubalgebra :=
    ⟨0,1,fun he => zero_ne_one ((map_zero τ).symm.trans ((congrArg τ he).trans h₁))⟩
  apply diagonal w K hK (fun m i k => (τ ((s i m).X ^ k)).re)
    (fun m => value τ.toLinearMap w (fun i => (s i m).X))
    (fun i k => (τ ((X i)^k)).re) (value τ.toLinearMap w X)
  · intro m i r
    exact (Complex.re_le_norm _).trans ((ht _).trans ((norm_pow_le _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hb' m i) _)))
  · intro m
    exact h (fun i => s i m)
  · intro i k
    exact Complex.continuous_re.continuousAt.tendsto.comp
      (hcont.continuousAt.tendsto.comp ((hs i).pow k))
  · unfold value
    apply (w.continuous.tendsto _).comp
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    exact (Complex.continuous_re.continuousAt.tendsto.comp
      (hcont.continuousAt.tendsto.comp ((hs i).mul (hs j))))

theorem quadratic_finite_tests (h₁ : τ 1 = 1) (w : Moments (Fin n)) :
    ObjectiveTransfer N τ (quadratic w) ↔ StairTransfer N τ (quadratic w) :=
  finite_tests_iff N τ h₁ _

/-- Corollary 18.1 on even cycles, with the same quantifiers on the
unrestricted tracial model as the five-cycle transfer statement. -/
theorem even_cycle_transfer [NeZero n] (hn : Even n) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    CycleTransfer w := by
  intro H _ _ _ N τ h₁ ht _ _ _
  apply (finite_tests_iff N τ h₁ (cycleObjective w)).mpr
  intro s
  let σ : State N.toStarSubalgebra :=
    { val := τ.toLinearMap
      one := h₁
      cyclic := ht
      positive := fun x => (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg x))).1 }
  obtain ⟨Y, hY, hl, hc⟩ := even_cycle hn σ s w hw
  exact ⟨dims, fun _ => Nat.succ_pos _, Y, hY, hl, hc⟩

end SynchronousBinary.Tsirelson.Weighted
