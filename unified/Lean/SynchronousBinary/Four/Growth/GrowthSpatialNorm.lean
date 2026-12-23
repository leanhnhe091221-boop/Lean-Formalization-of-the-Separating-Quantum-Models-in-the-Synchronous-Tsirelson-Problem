import SynchronousBinary.Four.Growth.GrowthSpatialComparison
import SynchronousBinary.Shared.Correlations.WordSpaceStar
import SynchronousBinary.Shared.Correlations.CStarTensorAlgebra

/-! Subexponential word growth gives contractivity of commuting evaluations
relative to the actual spatial operator norm, for every finite tensor expression. -/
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

theorem commuting_norm_le_spatial
    (P : Fin N → A) (hP : ∀ i, IsSelfAdjoint (P i))
    (hg : Tendsto (fun n : ℕ => (Module.finrank ℂ (wordSpace (K := ℂ) P n) : ℝ)^
      ((1 : ℝ)/n)) atTop (𝓝 1))
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : Function.Injective π)
    (ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (hρ : Function.Injective ρ)
    (α : A →⋆ₐ[ℂ] C) (β : B →⋆ₐ[ℂ] C) (hc : ∀ a b, Commute (α a) (β b))
    (m : ℕ) (hm : 0 < m) (a : I → A) (ha : ∀ j, a j ∈ wordSpace (K := ℂ) P m)
    (b : I → B) :
    ‖∑ j, α (a j)*β (b j)‖ ≤ ‖∑ j, completedSpatial (π (a j)) (ρ (b j))‖ := by
  let a' : I × I → A := fun p => star (a p.1)*a p.2
  let b' : I × I → B := fun p => star (b p.1)*b p.2
  have ha' (p : I × I) : a' p ∈ wordSpace (K := ℂ) P (m+m) :=
    wordSpace_mul_mem P (wordSpace_star_mem P hP (ha p.1)) (ha p.2)
  have he : (∑ p, α (a' p)*β (b' p)) =
      star (∑ j, α (a j)*β (b j)) * (∑ j, α (a j)*β (b j)) := by
    rw [commuting_sum_star α β hc, commuting_sum_mul α β hc]
  have hs : IsSelfAdjoint (∑ p, α (a' p)*β (b' p)) := by
    rw [he]
    exact .star_mul_self _
  have h := selfAdjoint_commuting_norm_le_spatial P hg π hπ ρ hρ α β hc
    (m+m) (by omega) a' ha' b' hs
  have ht : (∑ p, completedSpatial (π (a' p)) (ρ (b' p))) =
      star (∑ j, completedSpatial (π (a j)) (ρ (b j))) *
        (∑ j, completedSpatial (π (a j)) (ρ (b j))) := by
    rw [spatial_sum_star, spatial_sum_mul]
  rw [he, ht, CStarRing.norm_star_mul_self (x := ∑ j, α (a j)*β (b j)),
    CStarRing.norm_star_mul_self (x := ∑ j, completedSpatial (π (a j)) (ρ (b j)))] at h
  exact (sq_le_sq₀ (norm_nonneg (∑ j, α (a j)*β (b j)))
    (norm_nonneg (∑ j, completedSpatial (π (a j)) (ρ (b j))))).mp (by simpa only [pow_two] using h)

end SynchronousBinary.GrowthAnalysis
