import SynchronousBinary.Four.Exact.Maximizer
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Proposition 4.3 in matrix notation

The underlying space is Euclidean space over ℂ. The stationarity equations
use the six real coordinates in the same order as in Section 3.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Module LinearMap FourGraded

lemma matrixOperator_rank {d : ℕ} (A : Mat d) :
    dimC (range (matrixOperator A)) = (A.rank : ℝ) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℂ).toBasis
  rw [Matrix.rank_eq_finrank_range_toLin A b b]
  rfl

theorem stationary_matrix_stable {D d : ℕ} {P : Fin 4 → Mat d} {a : Fin 6 → ℝ}
    (ha : a ∈ omegaSet D) (hd : d ≤ D)
    (hP : ∀ i, IsStarProjection (P i)) (hir : Irreducible (matrixOperator ∘ P))
    (hc : ∀ i, Commute (P i) (∑ j, sixWeights a i j • P j))
    (hr : ∑ i, (P i).rank < 2 * d) :
    Stable (ranges (matrixOperator ∘ P)) ∧
      (∑ i, ((P i).rank - (d : ℝ) / 2)^2) = 1 := by
  have hd' : finrank ℂ (Space d) ≤ D := by simpa [Space] using hd
  have hi : ∀ i, IsIdempotentElem ((matrixOperator ∘ P) i) :=
    fun i => (hP i).isIdempotentElem.map matrixOperator
  have hlt : mass (ranges (matrixOperator ∘ P)) < 2 * dimC (Space d) := by
    have he : mass (ranges (matrixOperator ∘ P)) = ∑ i, ((P i).rank : ℝ) :=
      Finset.sum_congr rfl fun i _ => matrixOperator_rank (P i)
    rw [he, dimC_space]
    exact_mod_cast hr
  simpa only [Function.comp_apply, matrixOperator_rank, dimC_space] using
    stationary_stable ha hd' hi hir (stationary_of_matrix_commute hc) hlt

/-- Proposition 4.3 and its remark. We may take the same Ω_D for all
matrix sizes up to D, and it contains every algebraically independent tuple. -/
theorem exists_open_dense_stationary_stable (D : ℕ) :
    ∃ Ω : Set (Fin 6 → ℝ), IsOpen Ω ∧ Dense Ω ∧
      (∀ a, AlgebraicIndependent ℚ a → a ∈ Ω) ∧
      ∀ (a : Fin 6 → ℝ), a ∈ Ω → ∀ d ≤ D, ∀ P : Fin 4 → Matrix (Fin d) (Fin d) ℂ,
        (∀ i, IsStarProjection (P i)) → Irreducible (matrixOperator ∘ P) →
        (∀ i, Commute (P i) (∑ j, sixWeights a i j • P j)) →
        (∑ i, (P i).rank < 2 * d) →
        Stable (ranges (matrixOperator ∘ P)) ∧
          (∑ i, ((P i).rank - (d : ℝ) / 2)^2) = 1 :=
  ⟨omegaSet D, omegaSet_open D, omegaSet_dense D, fun _ ha => independent_mem_omegaSet D ha,
    fun _ ha _ hd _ => stationary_matrix_stable ha hd⟩

end SynchronousBinary.FourExact
