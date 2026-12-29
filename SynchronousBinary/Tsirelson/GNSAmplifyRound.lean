import SynchronousBinary.VonNeumannPositivePartTrace
import SynchronousBinary.TracialGNSVonNeumannRealization

/-! Projection rounding in a represented von Neumann algebra. The support
of the positive part of X + X* - 1 minimizes the trace distance to X even
among projections in the target of a possibly noninjective representation.
This avoids any uniform operator norm bound on the approximating elements. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.GNSAmplify
open VonNeumannOrder TracialPositivePart Filter
open scoped ComplexOrder CStarAlgebra Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable (ρ : B →ₚ[ℂ] ℂ) (htr : ∀ a b, ρ (a*b) = ρ (b*a))

lemma two_norm_sq (x : B) : ‖ρ.toPreGNS x‖^2 = (ρ (star x * x)).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), PositiveLinearMap.preGNS_inner_def]
  rfl

include htr in
private lemma distance_sq (x p : B) (hp : IsStarProjection p) :
    ‖ρ.toPreGNS x - ρ.toPreGNS p‖^2 =
      (ρ (star x * x)).re - (ρ (p * (x + star x - 1))).re := by
  rw [← map_sub, two_norm_sq, star_sub, hp.isSelfAdjoint.star_eq, sub_mul, mul_sub, mul_sub,
    hp.isIdempotentElem.eq, mul_sub, mul_add, mul_one]
  simp only [map_sub, map_add, Complex.sub_re, Complex.add_re, htr (star x) p]
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (φ : M.toStarSubalgebra →⋆ₐ[ℂ] B)

def round (x : M.toStarSubalgebra) := support M (x + star x - 1)⁺

lemma round_projection (x : M.toStarSubalgebra) : IsStarProjection (round M x) :=
  support_isProjection _ _

include htr in
lemma round_minimizes (x : M.toStarSubalgebra) (p : B) (hp : IsStarProjection p) :
    ‖ρ.toPreGNS (φ x) - ρ.toPreGNS (φ (round M x))‖ ≤ ‖ρ.toPreGNS (φ x) - ρ.toPreGNS p‖ := by
  let a := x + star x - 1
  have ha : IsSelfAdjoint a := by simp [a, IsSelfAdjoint, star_add, add_comm]
  have hpos (z : M.toStarSubalgebra) (hz : 0 ≤ z) : 0 ≤ φ z := by
    have h := star_mul_self_nonneg (φ (CFC.sqrt z))
    rwa [← map_star, ← map_mul, (CFC.sqrt_nonneg z).isSelfAdjoint.star_eq,
      CFC.sqrt_mul_sqrt_self _ hz] at h
  have eh : φ (round M x) * φ a = φ a⁺ := by
    rw [← map_mul]
    exact congrArg φ (positive_support_mul M a ha)
  have hle : φ a ≤ φ a⁺ := by
    apply sub_nonneg.mp
    have he : a⁺ - a = a⁻ := by
      rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add]
      exact CFC.posPart_sub_negPart a ha
    rw [← map_sub, he]
    exact hpos _ (CFC.negPart_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [distance_sq ρ htr _ _ ((round_projection M x).map φ), distance_sq ρ htr _ _ hp,
    ← map_star, ← map_add, ← map_one φ, ← map_sub]
  apply sub_le_sub_left
  change (ρ (p * φ a)).re ≤ (ρ (φ (round M x) * φ a)).re
  rw [eh]
  exact (projection_pairing_mono ρ htr p _ _ hp hle).trans
    (projection_pairing_le ρ htr p _ hp (hpos _ (CFC.posPart_nonneg _)))

include htr in
theorem round_tendsto (x : ℕ → M.toStarSubalgebra) (p : B) (hp : IsStarProjection p)
    (hx : Tendsto (fun n => ρ.toPreGNS (φ (x n))) atTop (𝓝 (ρ.toPreGNS p))) :
    Tendsto (fun n => ρ.toPreGNS (φ (round M (x n)))) atTop (𝓝 (ρ.toPreGNS p)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hx ⊢
  apply squeeze_zero (fun _ => norm_nonneg _) _ (show
      Tendsto (fun n => ‖ρ.toPreGNS (φ (x n)) - ρ.toPreGNS p‖ +
        ‖ρ.toPreGNS (φ (x n)) - ρ.toPreGNS p‖) atTop (𝓝 0) by simpa using hx.add hx)
  intro n
  have h := norm_sub_le_norm_sub_add_norm_sub
    (ρ.toPreGNS (φ (round M (x n)))) (ρ.toPreGNS (φ (x n))) (ρ.toPreGNS p)
  rw [norm_sub_rev (ρ.toPreGNS (φ (round M (x n)))) (ρ.toPreGNS (φ (x n)))] at h
  exact h.trans (add_le_add (round_minimizes ρ htr M φ (x n) p hp) le_rfl)

end SynchronousBinary.Tsirelson.GNSAmplify
