import SynchronousBinary.Tsirelson.DualRestricted

/-! §17. Applying the sign certificate to the localized analytic estimates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson
open Dual.Clusters AppendixB
open scoped ComplexOrder

/-- The finite sign test turns the two comparison estimates for a single
coefficient matrix into the factor cycle implication. -/
theorem factor_cycle_of_mixed_limits {K : Moments (Fin 4)}
    (hc : CentralEnclosure K)
    (hm : Band.MixedLimits (fun _ => Restricted.FaceTransfers) K)
    (hv : ShiftedChartIdentification K) : FactorFiveCycle := by
  obtain ⟨u,hu,ht,hp,hn,hs⟩ := finite_sign_test (upperSix K) hc
  obtain ⟨F,hF,hchart⟩ := hv u hu ht hp hn
  have he : diagonalForm F = polar u := funext fun i => funext fun j => hF i j
  intro H hH hI hC M
  refine Restricted.shifted_factor_cycle_of_charts K spectralRank u.t F hchart ht ?_ ?_ hm M
  · rw [he]
    exact polar_symm u
  · intro i
    rw [he,polar_diff]
    exact lt_trans (hs i).1 (by norm_num)

/-- Theorem 1.2 under the restricted mixed-coefficient limits and the
identification of the centered chart in the spectral basis. -/
theorem theorem_1_2_of_mixed_limits {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hτ : τ 1 = 1) (htr : ∀ a b, τ (a*b) = τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (hn : VonNeumannProjection.NormalOnPositive N τ) (hsep : SeparablePredual N.toStarSubalgebra)
    {K : Moments (Fin 4)} (hc : CentralEnclosure K)
    (hm : Band.MixedLimits (fun _ => Restricted.FaceTransfers) K)
    (hv : ShiftedChartIdentification K) :
    ConnesEmbeddable τ ↔ PairwiseAmplificationTest τ 5 :=
  theorem_1_2_of_factor_cycle N τ hτ htr hf hn hsep (factor_cycle_of_mixed_limits hc hm hv)

end SynchronousBinary.Tsirelson

