import SynchronousBinary.Four.Growth.GrowthFiniteSpatial
import SynchronousBinary.Shared.Projections.ProjectionSynchrony
import SynchronousBinary.Shared.Correlations.FiniteTensorCoordinates

/-! Explicit Euclidean finite-dimensional models, with both moment and synchrony bounds. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
variable {N : ℕ}
open FourWordSpan Filter Topology
open scoped ComplexOrder TensorProduct
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem exists_nearly_synchronous_euclidean_trace_model
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1)
    (htr : ∀ a b, τ (a*b) = τ (b*a))
    (hfaith : ∀ a, τ (star a*a) = 0 → a = 0)
    (P : Fin N → A) (hP : ∀ i, IsStarProjection (P i))
    (hg : Tendsto (fun n : ℕ => (Module.finrank ℂ (wordSpace (K := ℂ) P n) : ℝ)^
      ((1 : ℝ)/n)) atTop (𝓝 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
      ∃ (J : Type) (_ : Fintype J) (w : J → ℝ)
        (Q : Fin N → LocalSpace n →L[ℂ] LocalSpace n)
        (R : Fin N → LocalSpace m →L[ℂ] LocalSpace m) (η : J → BipartiteSpace n m),
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, ‖η j‖ = 1) ∧
        (∀ i, IsStarProjection (Q i)) ∧ (∀ i, IsStarProjection (R i)) ∧
        (∀ (i j : Option (Fin N)),
          |(∑ k, w k * (inner ℂ
            (TensorProduct.mapL (Option.elim' 1 Q i) (Option.elim' 1 R j) (η k)) (η k)).re) -
              (τ (Option.elim' 1 P i * Option.elim' 1 P j)).re| < ε) ∧
        ∀ i, ∑ k, w k * ‖TensorProduct.mapL (Q i) 1 (η k) -
          TensorProduct.mapL 1 (R i) (η k)‖^2 < 4*ε := by
  obtain ⟨V, W, hV, hW, J, hJ, w, Q₀, R₀, η₀, hw, hw1, hη₀, hQ₀, hR₀, he₀⟩ :=
    exists_finite_spatial_trace_mixture τ hτ htr hfaith P hP hg ε hε
  letI := hV
  letI := hW
  have hJne : Nonempty J := by
    by_contra hn
    haveI : IsEmpty J := not_nonempty_iff.mp hn
    simpa using hw1
  letI := hJne
  obtain ⟨n, m, hn, hm, Q, R, η, hQ, hR, hη, ht⟩ :=
    exists_euclidean_tensor_projection_model Q₀ hQ₀ R₀ hR₀ η₀ hη₀
  have he (i j : Option (Fin N)) :
      |(∑ k, w k * (inner ℂ (TensorProduct.mapL (Option.elim' 1 Q i)
        (Option.elim' 1 R j) (η k)) (η k)).re) -
        (τ (Option.elim' 1 P i * Option.elim' 1 P j)).re| < ε := by
    simpa only [ht] using he₀ i j
  refine ⟨n, m, hn, hm, J, hJ, w, Q, R, η, hw, hw1, hη, hQ, hR, he, fun i => ?_⟩
  apply weighted_tensor_discrepancy_lt (Q i) (R i) (hQ i) (hR i) w η (τ (P i)).re ε
  · simpa only [Option.elim'_some, Option.elim'_none, mul_one] using he (some i) none
  · simpa only [Option.elim'_some, Option.elim'_none, one_mul] using he none (some i)
  · simpa only [Option.elim'_some, (hP i).isIdempotentElem.eq] using he (some i) (some i)

end SynchronousBinary.GrowthAnalysis
