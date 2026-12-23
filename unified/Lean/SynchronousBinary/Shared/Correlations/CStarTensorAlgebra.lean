import SynchronousBinary.Shared.Correlations.CStarTensorDimension

/-! Multiplication and adjoint identities for finite tensor expressions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
variable {I J A B C H K : Type*} [Fintype I] [Fintype J]
  [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem commuting_sum_star (α : A →⋆ₐ[ℂ] C) (β : B →⋆ₐ[ℂ] C)
    (hc : ∀ a b, Commute (α a) (β b)) (a : I → A) (b : I → B) :
    star (∑ i, α (a i)*β (b i)) = ∑ i, α (star (a i))*β (star (b i)) := by
  simp only [star_sum, star_mul, ← map_star]
  apply Finset.sum_congr rfl
  intro i _
  exact (hc _ _).eq.symm

theorem commuting_sum_mul (α : A →⋆ₐ[ℂ] C) (β : B →⋆ₐ[ℂ] C)
    (hc : ∀ a b, Commute (α a) (β b)) (a : I → A) (b : I → B)
    (c : J → A) (d : J → B) :
    (∑ i, α (a i)*β (b i)) * (∑ j, α (c j)*β (d j)) =
      ∑ p : I × J, α (a p.1*c p.2)*β (b p.1*d p.2) := by
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, map_mul, (hc (c j) (b i)).mul_mul_mul_comm]

theorem spatial_sum_star (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (a : I → A) (b : I → B) :
    star (∑ i, completedSpatial (π (a i)) (ρ (b i))) =
      ∑ i, completedSpatial (π (star (a i))) (ρ (star (b i))) := by
  simp only [map_star, completedSpatial_star]
  exact star_sum Finset.univ (fun i => completedSpatial (π (a i)) (ρ (b i)))

theorem spatial_sum_mul (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (a : I → A) (b : I → B) (c : J → A) (d : J → B) :
    (∑ i, completedSpatial (π (a i)) (ρ (b i))) *
        (∑ j, completedSpatial (π (c j)) (ρ (d j))) =
      ∑ p : I × J, completedSpatial (π (a p.1*c p.2)) (ρ (b p.1*d p.2)) := by
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  simp only [map_mul, completedSpatial_mul]

end SynchronousBinary.GrowthAnalysis
