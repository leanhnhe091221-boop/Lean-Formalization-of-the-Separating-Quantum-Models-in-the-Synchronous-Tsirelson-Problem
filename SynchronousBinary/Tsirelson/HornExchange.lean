import SynchronousBinary.Tsirelson.HornMean
import SynchronousBinary.Tsirelson.HornBlockGrid
import SynchronousBinary.Tsirelson.HornRankDef
import SynchronousBinary.Tsirelson.HornFromFlags

/-! Exchange one set of spectral weights for ranks, with a common
tolerance for the first moment and the intersection error. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exchange_of_rank
    (hrank : ∀ {D : ℕ} {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      MatrixPolar B → ∀ (τ : B →ₚ[ℂ] ℂ), τ 1 = 1 → (∀ x y, τ (x*y) = τ (y*x)) →
      ∀ (E : Fin 3 → Fin (D+1) → B), (∀ j a, IsStarProjection (E j a)) →
        (∀ j a b, a ≠ b → E j a * E j b = 0) → ∀ {η : ℝ},
        BlockRank τ (fun q : Fin 3 × Fin D =>
          ∑ a : Fin (D+1), if q.2.val < a.val then E q.1 a else 0) η → PreciseFlags τ E η) :
    Exchange (fun A => MatrixPolar A) := by
  intro η hη
  let δ := η^2/24
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨ε,D₀,hε,h⟩ := block_grid hδ
  refine ⟨min ε δ,D₀,lt_min hε hδ,?_⟩
  intro D hD hD₀ A _ _ _ hp τ h1 ht E hE
  have hb := h hD hD₀ τ h1 ht E (hE.trans (min_le_left _ _))
  have hm := grid_mean τ h1 E (hE.trans (min_le_right _ _))
  obtain ⟨G,_,_,_,V,hv,hd,hw⟩ :=
    hrank hp τ h1 ht (fun j => (E j).P) (fun j => (E j).proj) (fun j => (E j).orth) hb
  have hs : Real.sqrt (24*δ) = η := by
    rw [show 24*δ = η^2 by unfold δ; ring,Real.sqrt_sq hη.le]
  simpa only [hs] using exchange_of_flags hD τ h1 E hδ hm V hv hd hw

end SynchronousBinary.Tsirelson.Weighted.Horn
