import SynchronousBinary.Shared.Correlations.WordSpaceMultiplication
import SynchronousBinary.Four.Growth.SubexponentialComparison
import SynchronousBinary.Four.Approximation.FourFiltration

/-! The norm comparison supplied by subexponential word growth, for actual
commuting representations and actual completed spatial operators. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
variable {N : ℕ}
open FourWordSpan Filter Topology
variable {I A B C H K : Type*} [Fintype I]
  [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem selfAdjoint_commuting_norm_le_spatial
    (P : Fin N → A)
    (hg : Tendsto (fun n : ℕ => (Module.finrank ℂ (wordSpace (K := ℂ) P n) : ℝ)^
      ((1 : ℝ)/n)) atTop (𝓝 1))
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : Function.Injective π)
    (ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (hρ : Function.Injective ρ)
    (α : A →⋆ₐ[ℂ] C) (β : B →⋆ₐ[ℂ] C) (hc : ∀ a b, Commute (α a) (β b))
    (m : ℕ) (hm : 0 < m) (a : I → A) (ha : ∀ j, a j ∈ wordSpace (K := ℂ) P m)
    (b : I → B) (hs : IsSelfAdjoint (∑ j, α (a j)*β (b j))) :
    ‖∑ j, α (a j)*β (b j)‖ ≤ ‖∑ j, completedSpatial (π (a j)) (ρ (b j))‖ := by
  apply le_of_subexponential_power_bounds
    (fun n => (Module.finrank ℂ (wordSpace (K := ℂ) P n) : ℝ))
    (fun _ => Nat.cast_nonneg _) hg m hm
    ‖∑ j, α (a j)*β (b j)‖ ‖∑ j, completedSpatial (π (a j)) (ρ (b j))‖
    (norm_nonneg (∑ j, α (a j)*β (b j)))
    (norm_nonneg (∑ j, completedSpatial (π (a j)) (ρ (b j))))
  intro k
  let a' : SquareIndex I k → wordSpace (K := ℂ) P (m*2^k) :=
    fun j => ⟨squareFactors a k j, squareFactors_mem_wordSpace P m a ha k j⟩
  have h := cstar_sum_dimension_bound π hπ ρ hρ α β
    (wordSpace (K := ℂ) P (m*2^k)) a' (squareFactors b k)
  change ‖∑ j : SquareIndex I k, α (squareFactors a k j)*β (squareFactors b k j)‖ ≤
    (Module.finrank ℂ (wordSpace (K := ℂ) P (m*2^k)) : ℝ) *
      ‖∑ j : SquareIndex I k,
        completedSpatial (π (squareFactors a k j)) (ρ (squareFactors b k j))‖ at h
  rw [represented_sum_squareFactors α β hc, spatial_sum_squareFactors,
    hs.norm_pow_two_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left (norm_pow_le' (∑ j, completedSpatial (π (a j)) (ρ (b j))) (by positivity : 0 < (2^k : ℕ))) (Nat.cast_nonneg _))

end SynchronousBinary.GrowthAnalysis
