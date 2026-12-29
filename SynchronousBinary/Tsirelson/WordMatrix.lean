import SynchronousBinary.Tsirelson.WordVisible
import SynchronousBinary.Tsirelson.Definitions
import SynchronousBinary.MatrixUltraproductMomentCharacterization
import SynchronousBinary.VonNeumannCStarOrder
import SynchronousBinary.FourCStarTrace

/-! First step of Proposition 9.1. For each fixed t ≠ 0, E₅ transports
the entire face and all five coefficients of its field pairing to one
matrix tracial ultraproduct. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open MatrixAnalysis FourGraded Filter
open scoped ComplexOrder

theorem matrix_field_of_E_five (hE : E 5) {m : Moments (Fin 5)}
    (r : NormalTracialRealization m) (w : Fin 4 → ℝ) (c t : ℝ)
    (ht : t ≠ 0) (hf : face r.projections w c t) :
    ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
      (M : VonNeumannAlgebra (MatrixTraceHilbert d hd (hyperfilter ℕ)))
      (σ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (F : MatrixTracialQuotient d (hyperfilter ℕ : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra)
      (Q : Fin 5 → M.toStarSubalgebra),
      σ 1 = 1 ∧ (∀ a b, σ (a*b) = σ (b*a)) ∧
      (∀ a, σ (star a*a) = 0 → a = 0) ∧ VonNeumannProjection.NormalOnPositive M σ ∧
      (∀ x, σ (F x) = matrixUltratrace d hd (hyperfilter ℕ) x) ∧
      (∀ i, IsStarProjection (Q i)) ∧ (∀ i j, (σ (Q i*Q j)).re = m i j) ∧
      face Q w c t ∧ ∀ a₂ a₁ u v z : ℝ,
        (r.trace (r.projections 4 * field r.projections w a₂ a₁ u v z)).re =
          (σ (Q 4 * field Q w a₂ a₁ u v z)).re := by
  obtain ⟨d, hd, M, σ, F, Q, hσ, cyc, faith, normal, he, hq, hm⟩ :=
    (matrixApproximable_iff_normal_matrix_ultraproduct m).mp (hE m ⟨r⟩)
  refine ⟨d, hd, M, σ, F, Q, hσ, cyc, faith, normal, he, hq, hm, ?_⟩
  exact visible_field (realTrace r.trace).toLinearMap (realTrace σ).toLinearMap
    r.projections Q w c t
    (congrArg Complex.re r.normalized) (congrArg Complex.re hσ)
    (fun a b => congrArg Complex.re (r.cyclic a b))
    (fun a b => congrArg Complex.re (cyc a b))
    (realTrace_faithful σ faith) r.isProjection hq
    (fun i j => (r.moments i j).symm.trans (hm i j).symm) ht hf

end SynchronousBinary.Tsirelson.Word
