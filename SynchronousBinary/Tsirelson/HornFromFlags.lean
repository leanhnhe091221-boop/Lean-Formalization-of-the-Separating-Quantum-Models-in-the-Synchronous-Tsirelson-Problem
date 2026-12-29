import SynchronousBinary.Tsirelson.HornFromFlagsInput
import SynchronousBinary.Tsirelson.WeightedBalance

/-! Pass from the intersection inequalities of the three spectral flags
to the matrix model in the exchanged grid. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open MatrixAnalysis
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Balance all three flags by a common change of coordinates. The
successive orthogonal differences retain equal ranks. After normalization,
the square of the Hilbert–Schmidt error is bounded by 24δ. -/
theorem exchange_of_flags {D : ℕ} (hD : 0 < D)
    {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (h1 : τ 1 = 1) (E : Fin 3 → Partition A (D+1))
    {δ : ℝ} (hδ : 0 < δ)
    (hmean : 1-δ ≤ ∑ j, ∑ a, (τ ((E j).P a)).re * ((a.val : ℝ) / D))
    {G : Type} [Fintype G] [DecidableEq G] [Nonempty G]
    (V : Fin 3 → ℕ → Submodule ℂ (EuclideanSpace ℂ (Fin D × G)))
    (hmono : ∀ j, Monotone (V j))
    (hdim : ∀ j p, p ≤ D → Module.finrank ℂ (V j p) = p * Fintype.card G)
    (hsem : ∀ W : Submodule ℂ (EuclideanSpace ℂ (Fin D × G)),
      ∑ j, ∑ a, (τ ((E j).P a)).re * Module.finrank ℂ ↥(V j a.val ⊓ W) ≤
        (Module.finrank ℂ W : ℝ) + δ * D * Fintype.card G) :
    ∃ (d : ℕ) (_ : 0 < d) (B : Fin 3 → Partition (CMatrix d) D),
      (∀ j, Uniform (B j)) ∧
      hsNorm ((∑ j, (B j).diag ((E j).tail τ)) - 1) ≤ Real.sqrt (24 * δ) := by
  have hd : Module.finrank ℂ (EuclideanSpace ℂ (Fin D × G)) = D * Fintype.card G := by
    rw [finrank_euclideanSpace,Fintype.card_prod,Fintype.card_fin]
  have hm : 0 < Fintype.card G := Fintype.card_pos
  have ht := total_dimension τ E hD hd hmean V hdim
  obtain ⟨g,hg⟩ := Balance.balance (traceMass τ E) (traceMass_nonneg τ E)
    (flagFamily V) (δ * D * Fintype.card G) (by positivity)
    (fun W => by rw [Fintype.sum_prod_type]; exact hsem W) ht
  exact exchange_after_balance τ E hD hm h1 hd V hmono hdim g hg

end SynchronousBinary.Tsirelson.Weighted.Horn
