import SynchronousBinary.Tsirelson.CentralCutTransfer
import SynchronousBinary.Tsirelson.WeightedHornFactor
import SynchronousBinary.Tsirelson.GNSAmplify
import SynchronousBinary.TracialGNSPositiveNormality

/-! A failed projection test is witnessed by an extreme trace. In its
factor representation the successful tests still hold. This replaces
the direct integral selection in Section 17. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.Tsirelson.CentralCut
open scoped ComplexOrder CStarAlgebra
open Weighted.Horn TracialGNS Amplify

theorem extreme_failure {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (ht : τ 1 = 1) (htr : ∀ a b, τ (a*b) = τ (b*a))
    {n : ℕ} (hn : ¬ AmplificationTest τ n) :
    ∃ σ : A →ₚ[ℂ] ℂ, σ 1 = 1 ∧ (∀ a b, σ (a*b) = σ (b*a)) ∧
      (fun a => σ a) ∈ (traces A).extremePoints ℝ ∧ ¬ AmplificationTest σ n := by
  obtain ⟨x, hx, hb⟩ := failure τ.toLinearMap ht (m := n) hn
  let S : Set (A → ℂ) := {f | (f x).re ≤ 0}
  have hc : IsClosed S := isClosed_le (Complex.continuous_re.comp (continuous_apply _))
    continuous_const
  have hv : Convex ℝ S := by
    intro f hf g hg a b ha hb _
    change ((a • f + b • g) x).re ≤ 0
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Complex.add_re,
      ← Complex.coe_smul, ← Complex.coe_smul, smul_eq_mul, smul_eq_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hf) (mul_nonpos_of_nonneg_of_nonpos hb hg)
  by_contra h
  apply hx.not_ge
  refine traces_induction hc hv ?_ (trace_mem τ ht htr)
  intro f hf
  obtain ⟨σ, rfl⟩ := positive_of_trace hf.1
  refine hb σ.toLinearMap hf.1.1 ?_
  by_contra h'
  exact h ⟨σ, hf.1.1, hf.1.2.2.2.1, hf, h'⟩

theorem test_of_gns {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b) = τ (b*a))
    {n : ℕ} (hn : AmplificationTest (vonNeumannTrace τ htr) n) : AmplificationTest τ n := by
  intro k hk P hp
  let π := onEntries (k := k) (intoVonNeumann τ htr)
  have h := hn k hk (fun i => π (P i)) (fun i => (hp i).map π)
  simpa only [← map_mul,π,onEntries_apply,vonNeumannTrace_into] using h

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H)
local notation "A" => M.toStarSubalgebra

/-- Reduction to finite factors. The original trace need only be faithful,
normalized and tracial. The factor trace is additionally normal. -/
theorem factor_counterexample (τ : A →ₚ[ℂ] ℂ) (ht : τ 1 = 1)
    (htr : ∀ a b, τ (a*b) = τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    {m n : ℕ} (ha : AmplificationTest τ m) (hn : ¬ AmplificationTest τ n) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N : VonNeumannAlgebra K) (ν : N.toStarSubalgebra →ₚ[ℂ] ℂ),
      VonNeumannFactor.IsFactor N ∧ ν 1 = 1 ∧ (∀ a b, ν (a*b)=ν (b*a)) ∧
      (∀ a, ν (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnPositive N ν ∧
      VonNeumannProjection.NormalOnProjections N ν ∧ AmplificationTest ν m ∧
      ¬ AmplificationTest ν n := by
  obtain ⟨σ, h1, hσ, he, hb⟩ := extreme_failure τ ht htr hn
  have hσm := AmplificationTest.change_trace M τ σ ht h1 htr hσ hf ha
  exact ⟨σ.GNS, inferInstance, inferInstance, inferInstance, vonNeumannAlgebra σ hσ,
    vonNeumannTrace σ hσ, extreme_factor σ hσ h1 he, (vonNeumannTrace_one σ hσ).trans h1,
    vonNeumannTrace_cyclic σ hσ, vonNeumannTrace_faithful σ hσ,
    vonNeumannTrace_normal_positive σ hσ, vonNeumannTrace_normal σ hσ,
    AmplificationTest.gns M σ h1 hσ hσm, fun h => hb (test_of_gns σ hσ h)⟩

end SynchronousBinary.Tsirelson.CentralCut
