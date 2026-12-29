import SynchronousBinary.Tsirelson.CentralCutFactor
import SynchronousBinary.Tsirelson.EmbeddingTests
import SynchronousBinary.Tsirelson.EmbeddingAmplification
import SynchronousBinary.FourProjectionApproximation

/-! §17. Passing from the factor case of the five-projection test to
the general case. The hypothesis in this module concerns finite factors
only and is stated explicitly. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

namespace SynchronousBinary.Tsirelson
open VonNeumannProjection VonNeumannFactor
open scoped ComplexOrder

/-- The factor case, expressed purely in terms of approximation in all
amplifications. No separability is needed for this formulation. -/
def FactorFiveTests : Prop :=
  ∀ {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : VonNeumannAlgebra K) (ν : N.toStarSubalgebra →ₚ[ℂ] ℂ),
    IsFactor N → ν 1 = 1 → (∀ a b, ν (a*b) = ν (b*a)) →
    (∀ a, ν (star a*a)=0 → a=0) → NormalOnPositive N ν → NormalOnProjections N ν →
    AmplificationTest ν 5 → ∀ n, AmplificationTest ν n

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hτ : τ 1 = 1) (htr : ∀ a b, τ (a*b) = τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)

include hτ htr hf

/-- Use an extreme trace witnessing a failed test, preserving the
successful five-projection test in its GNS factor. -/
theorem all_of_factor_tests (h : FactorFiveTests) (ha : AmplificationTest τ 5) :
    ∀ n, AmplificationTest τ n := by
  intro n
  by_contra hb
  obtain ⟨K,hK,hI,hC,N,ν,hN,hu,ht,hfaith,hn,hp,h5,hb'⟩ :=
    CentralCut.factor_counterexample M τ hτ htr hf ha hb
  exact hb' (h N ν hN hu ht hfaith hn hp h5 n)

variable (hn : NormalOnPositive M τ)
include hn

/-- No four projections, in any amplification, can witness failure of
embeddability. This statement does not require the factor reduction. -/
theorem four_pairwise_tests : PairwiseAmplificationTest τ 4 := by
  intro k hk P hp ε hε
  obtain ⟨G,hG,hI,hC,V,θ,q,hu,ht,_,_,_,hq⟩ := amplification_model M τ hτ htr hf hn k hk
  obtain ⟨d,hd,Q,hQ,he⟩ := four_projection_complex_approximation θ hu ht
    (fun i => q.symm (P i)) (fun i => (hp i).map q.symm) ε hε
  refine ⟨d,hd,Q,hQ,fun i j _ => ?_⟩
  have hq' (x : Matrix (Fin k) (Fin k) M.toStarSubalgebra) :
      (∑ l, τ (x l l)) / (k : ℂ) = θ (q.symm x) := by
    rw [div_eq_iff (by exact_mod_cast hk.ne' : (k : ℂ) ≠ 0), mul_comm, hq,q.apply_symm_apply]
  rw [hq',map_mul]
  exact he i j

variable (hsep : SeparablePredual M.toStarSubalgebra)
include hsep

/-- Theorem 1.2 reduced to passing from five to arbitrary finite tuples in
amplifications of one factor. -/
theorem theorem_1_2_of_factor_tests (h : FactorFiveTests) :
    ConnesEmbeddable τ ↔ PairwiseAmplificationTest τ 5 := by
  refine ⟨fun he => he.pairwise 5,fun ha => ?_⟩
  exact (connes_iff_all_tests τ hτ htr hf hn hsep).mpr
    (all_of_factor_tests M τ hτ htr hf h ((amplificationTest_iff_pairwise τ htr 5).mpr ha))

/-- Under the factor implication a single five-projection tuple gives a
uniform gap from matrices for each nonembeddable algebra. -/
theorem five_witness_of_factor_tests (h : FactorFiveTests) (he : ¬ ConnesEmbeddable τ) :
    ∃ (k : ℕ), 0 < k ∧ ∃ P : Fin 5 → Matrix (Fin k) (Fin k) M.toStarSubalgebra,
      (∀ i, IsStarProjection (P i)) ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ d : ℕ, 0 < d → ∀ Q : Fin 5 → Matrix (Fin d) (Fin d) ℂ,
        (∀ i, IsStarProjection (Q i)) → ∃ i j, i ≤ j ∧
          ε ≤ ‖(∑ l, τ ((P i * P j) l l)) / k - Matrix.trace (Q i * Q j) / (d : ℂ)‖ := by
  have ha := (theorem_1_2_of_factor_tests M τ hτ htr hf hn hsep h).not.mp he
  unfold PairwiseAmplificationTest at ha
  push Not at ha
  exact ha

end SynchronousBinary.Tsirelson

