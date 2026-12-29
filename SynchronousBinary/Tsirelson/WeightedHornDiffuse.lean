import SynchronousBinary.Tsirelson.WeightedHornMatrix
import SynchronousBinary.Tsirelson.WeightedHornReverse

/-! Corollary 18.1 with only the diffuse finite-factor spectral input
and the obstruction on the unweighted pentagon. The atomic factor case,
the reduction to factors and the passage to matrix limits are internal. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted
open VonNeumannProjection VonNeumannFactor Horn
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

/-- Equal-bin Horn statement in diffuse finite factors. Each of the
three spectral lists has length n for every positive n, with the
same permutation convention as in Horn.Listed. -/
def DiffuseHorn : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
    IsFactor N → Diffuse N → τ 1 = 1 → (∀ x y, τ (x*y) = τ (y*x)) →
    (∀ x, τ (star x*x) = 0 → x = 0) → NormalOnPositive N τ →
    (∀ V, star V * V = (1 : N.toStarSubalgebra) → V * star V = 1) →
    ∀ {X Y : N.toStarSubalgebra}, IsSelfAdjoint X → IsSelfAdjoint Y → Fits τ X Y

theorem horn_pair_of_diffuse_horn (h : DiffuseHorn) : HornPair := by
  apply horn_pair_of_factor_approximation
  intro H _ _ _ N τ hf hτ ht hfaith hn hfin X Y hx hy K hX hY
  by_cases hd : Diffuse N
  · exact data_mem_of_fits τ (h N τ hf hd hτ ht hfaith hn hfin hx hy) hX hY
  · exact subset_closure (atomic_data N τ hf hτ ht hfaith hd hx hy hX hY)

theorem triangle_infima_of_diffuse_horn (h : DiffuseHorn)
    (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) :
    SameInfima (cycleObjective w) :=
  (horn_pair_iff_infima w hw).mp (horn_pair_of_diffuse_horn h)

theorem cycle_infima_of_diffuse_horn (h : DiffuseHorn) (h5 : ¬ C)
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    (SameInfima (cycleObjective w) ↔ n = 3 ∨ Even n) ∧
    (n ≠ 3 → Odd n → FiniteInfimumGap (cycleObjective w)) :=
  cycle_infimum_classification (horn_pair_of_diffuse_horn h) h5 hn w hw

end SynchronousBinary.Tsirelson.Weighted
