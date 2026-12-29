import SynchronousBinary.Tsirelson.WeightedEven
import SynchronousBinary.Tsirelson.SmallAtoms

/-! A gap witness with finite laws. We record an actual trial tuple in a
faithful normal tracial model and a positive uniform lower gap for all
matrix-limit tuples with the same laws. Feasibility on the matrix side is
also certified, even when the weights have arbitrary signs. -/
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

def AtomsTransfer (w : Objective n) : Prop :=
  ∀ s : Fin n → Atoms N.toStarSubalgebra,
    Feasible w (fun i k => (τ ((s i).eval ^ k)).re) (value τ.toLinearMap w (fun i => (s i).eval))

/-- Lemma 4.1 with ordered lists of real spectral points and orthogonal
spectral projections, allowing a different number of atoms at each vertex. -/
theorem atoms_tests_iff (h₁ : τ 1 = 1) (w : Objective n) :
    ObjectiveTransfer N τ w ↔ AtomsTransfer N τ w := by
  rw [finite_tests_iff N τ h₁]
  constructor
  · intro h s
    simpa only [Atoms.staircase] using h (fun i => (s i).toStair)
  · intro h s
    simpa only [Stair.toAtoms_eval] using h (fun i => (s i).toAtoms)

theorem infeasible_gap (w : Objective n) (law : Fin n → ℕ → ℝ) (b K : ℝ) (hK : 0 < K)
    (hm : ∀ i r, law i (r+r) ≤ K^(r+r)) (h : ¬ Feasible w law b) :
    ∃ ε : ℝ, 0 < ε ∧ ¬ Feasible w law (b+ε) := by
  by_contra! he
  apply h
  let c := fun m : ℕ => b + 1 / ((m : ℝ)+1)
  apply diagonal w K hK (fun _ => law) c law b (fun _ => hm)
    (fun m => he _ (by positivity)) (fun _ _ => tendsto_const_nhds)
  simpa only [add_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add b

def HasFiniteGap (w : Objective n) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
    τ 1 = 1 ∧ (∀ x y, τ (x*y) = τ (y*x)) ∧ (∀ x, τ (star x*x) = 0 → x = 0) ∧
    VonNeumannProjection.NormalOnPositive N τ ∧
    (∀ V, star V * V = (1 : N.toStarSubalgebra) → V * star V = 1) ∧
    ∃ (s : Fin n → Atoms N.toStarSubalgebra) (ε : ℝ),
      0 < ε ∧ (∀ i, IsSelfAdjoint (s i).eval) ∧
      (∃ c, Feasible w (fun i k => (τ ((s i).eval ^ k)).re) c) ∧
      ∀ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (Y : Fin n → MQ d),
        (∀ i, IsSelfAdjoint (Y i)) →
        (∀ i (k : ℕ), (utrace d hd ((Y i)^k)).re = (τ ((s i).eval ^ k)).re) →
        value τ.toLinearMap w (fun i => (s i).eval) + ε < value (utrace d hd) w Y

theorem finite_gap (h₁ : τ 1 = 1) (ht : ∀ x y, τ (x*y) = τ (y*x))
    (hf : ∀ x, τ (star x*x) = 0 → x = 0) (hno : VonNeumannProjection.NormalOnPositive N τ)
    (hfin : ∀ V, star V * V = (1 : N.toStarSubalgebra) → V * star V = 1)
    (w : Objective n) (h : ¬ ObjectiveTransfer N τ w) : HasFiniteGap w := by
  rw [atoms_tests_iff N τ h₁] at h
  obtain ⟨s,hs⟩ := not_forall.mp h
  let X := fun i => (s i).eval
  let K := ‖X‖ + 1
  have hK : 0 < K := by unfold K; positivity
  let _ : Nontrivial N.toStarSubalgebra :=
    ⟨0,1,fun he => zero_ne_one ((map_zero τ).symm.trans ((congrArg τ he).trans h₁))⟩
  have hb (i) : ‖X i‖ ≤ K := (norm_le_pi_norm X i).trans (by unfold K; linarith)
  have hb' (i) (r : ℕ) : (τ ((X i)^(r+r))).re ≤ K^(r+r) :=
    (Complex.re_le_norm _).trans ((norm_trace_le_traceTwoNorm τ h₁ _).trans
      ((traceTwoNorm_le τ h₁ _).trans ((norm_pow_le _ _).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hb i) _))))
  obtain ⟨ε,hε,he⟩ := infeasible_gap w _ _ K hK hb' hs
  refine ⟨H, inferInstance, inferInstance, inferInstance, N, τ, h₁, ht, hf, hno, hfin,
    s, ε, hε, fun i => ?_, ?_, ?_⟩
  · rw [← Atoms.staircase]
    exact (s i).toStair.X_sa
  · let σ : State N.toStarSubalgebra :=
      { val := τ.toLinearMap
        one := h₁
        cyclic := ht
        positive := fun x => (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg x))).1 }
    let Y := fun i => (s i).toStair.Y σ true
    refine ⟨value tr w Y, dims, fun _ => Nat.succ_pos _, Y,
      fun i => (s i).toStair.Y_sa σ true, ?_, le_rfl⟩
    intro i k
    change _ = (τ ((s i).eval ^ k)).re
    rw [← Atoms.staircase]
    exact ((s i).toStair.powers σ true k).1
  · intro d hd Y hY hl
    exact lt_of_not_ge fun hh => he ⟨d, hd, Y, hY, hl, hh⟩

variable [NeZero n]

theorem cycle_gap_iff (w : Fin n → ℝ) :
    ¬ CycleTransfer w ↔ HasFiniteGap (cycleObjective w) := by
  constructor
  · intro h
    by_contra h'
    apply h
    intro H _ _ _ N τ h₁ ht hf hno hfin
    exact of_not_not fun hn => h' (finite_gap N τ h₁ ht hf hno hfin (cycleObjective w) hn)
  · rintro ⟨H,hN,hI,hC,N,τ,h₁,ht,hf,hno,hfin,s,ε,hε,hsa,_,hg⟩ h
    obtain ⟨d,hd,Y,hY,hl,hc⟩ := h N τ h₁ ht hf hno hfin (fun i => (s i).eval) hsa
    exact not_lt_of_ge hc ((lt_add_of_pos_right _ hε).trans (hg d hd Y hY hl))

theorem odd_cycle_gap (hn : Odd n) (h5 : 5 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (h : ¬ C) : HasFiniteGap (cycleObjective w) :=
  (cycle_gap_iff w).mp (odd_obstruction hn h5 w hw h)

end SynchronousBinary.Tsirelson.Weighted
