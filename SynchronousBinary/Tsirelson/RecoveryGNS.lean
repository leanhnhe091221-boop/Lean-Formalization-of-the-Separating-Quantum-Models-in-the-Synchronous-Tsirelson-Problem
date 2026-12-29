import SynchronousBinary.Tsirelson.SplitTransfer
import SynchronousBinary.TracialGNSPositiveNormality

/-! The normal finite tracial case of the transfer statement in Theorem 5.1
suffices for the C⋆-algebra tuples used in Proposition 6.1. -/
noncomputable section
set_option autoImplicit false
namespace SynchronousBinary.Tsirelson.Recovery
open scoped ComplexOrder

/-- Pull transfer of the two perturbations back through a trace-preserving
star homomorphism. Its kernel need not be zero. -/
theorem pair_transfer_pullback {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {τ : A →ₗ[ℂ] ℂ} {ν : B →ₗ[ℂ] ℂ} (π : A →⋆ₐ[ℂ] B)
    (hπ : ∀ a, ν (π a) = τ a) {t : ℝ} (H : Split.PairTransfers ν t) :
    Split.PairTransfers τ t := by
  intro X hX
  obtain ⟨d,hd,Y,hY,hl,hc⟩ := H (π ∘ X) (fun i => (hX i).map π)
  refine ⟨d,hd,Y,hY,?_,hc.trans (le_of_eq ?_)⟩
  · intro i r
    rw [hl, Function.comp_apply, ← map_pow, hπ]
  · have h₁ := hπ ((X 3 - X 1 - (t:ℂ) • X 0)^2)
    have h₂ := hπ ((X 4 - X 2 + (t:ℂ) • X 0)^2)
    have h₃ := hπ (X 1 * X 2)
    simp only [map_pow, map_add, map_sub, map_smul, map_mul] at h₁ h₂ h₃
    simp only [Split.PairScore, Function.comp_apply, h₁, h₂, h₃]

/-- The trace GNS construction gives a faithful normal finite source while
preserving all individual powers and both terms of the score. -/
theorem pair_transfer_of_normal (t : ℝ)
    (H : ∀ {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (M : VonNeumannAlgebra K) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ),
      τ 1 = 1 → (∀ a b, τ (a*b)=τ (b*a)) → (∀ a, τ (star a*a) = 0 → a = 0) →
      VonNeumannProjection.NormalOnPositive M τ →
      (∀ V, star V * V = (1 : M.toStarSubalgebra) → V * star V = 1) →
      Split.PairTransfers τ.toLinearMap t)
    {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hn : τ 1 = 1) (ht : ∀ a b, τ (a*b)=τ (b*a)) :
    Split.PairTransfers τ.toLinearMap t := by
  obtain ⟨M,ν,π,hν,htr,hf,hno,_,hfin,hπ,_⟩ :=
    TracialGNS.exists_normal_finite_vonNeumann_extension τ ht
  exact pair_transfer_pullback π hπ (H M ν (hν.trans hn) htr hf hno hfin)

end SynchronousBinary.Tsirelson.Recovery
