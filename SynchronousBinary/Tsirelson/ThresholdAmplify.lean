import SynchronousBinary.Tsirelson.ThresholdTensor
import SynchronousBinary.RepresentedAmplifiedTrace
import SynchronousBinary.TracialSequenceTrace
import Mathlib.Analysis.CStarAlgebra.CStarMatrix

/-! Normalized amplifications and diagonal embeddings for a tensor family. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open Matrix
open scoped ComplexOrder

namespace Model
open MatrixSpectral

variable (D : Model) (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]

abbrev matrixIso : Matrix I I D.A ≃⋆ₐ[ℂ] CStarMatrix I I D.A :=
  CStarMatrix.ofMatrixStarAlgEquiv

def matrixState : CStarMatrix I I D.A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    ((Fintype.card I : ℂ)⁻¹ • (representedTrace (D.matrixIso I) D.tr).toLinearMap)
    (by
      intro a ha
      change 0 ≤ (Fintype.card I : ℂ)⁻¹ * representedTrace (D.matrixIso I) D.tr a
      exact mul_nonneg (by positivity) ((representedTrace _ _).map_nonneg ha))

def amp : Model where
  A := CStarMatrix I I D.A
  tr := D.matrixState I
  unit := by
    change (Fintype.card I : ℂ)⁻¹ * representedTrace (D.matrixIso I) D.tr 1 = _
    rw [(representedTrace_properties _ _ D.unit D.cyclic).1, inv_mul_cancel₀ (by positivity)]
  cyclic a b := by
    change (Fintype.card I : ℂ)⁻¹ * representedTrace (D.matrixIso I) D.tr (a*b) =
      (Fintype.card I : ℂ)⁻¹ * representedTrace (D.matrixIso I) D.tr (b*a)
    rw [(representedTrace_properties _ _ D.unit D.cyclic).2]

theorem ampTrace (a : Matrix I I D.A) :
    (D.amp I).tr (D.matrixIso I a) = (Fintype.card I : ℂ)⁻¹ * D.tr a.trace := by
  change (Fintype.card I : ℂ)⁻¹ * representedTrace (D.matrixIso I) D.tr (D.matrixIso I a) = _
  rw [representedTrace_map]
  simp only [trace, diag_apply, map_sum]

variable {I}
variable {E : Model} (e : I → E.A →⋆ₐ[ℂ] D.A)

def diagHom : E.A →⋆ₐ[ℂ] Matrix I I D.A where
  toFun a := diagonal (fun i => e i a)
  map_zero' := by simp
  map_one' := by simp [diagonal_one]
  map_add' a b := by simp [diagonal_add]
  map_mul' a b := by simp [diagonal_mul_diagonal]
  commutes' z := by
    simp only [Algebra.algebraMap_eq_smul_one]
    ext i j
    by_cases h : i = j
    · subst j; simp
    · simp [diagonal_apply_ne _ h, one_apply_ne h]
  map_star' a := by
    simp [star_eq_conjTranspose]
    exact fun i => map_star (e i) a

def embed : E.A →⋆ₐ[ℂ] (D.amp I).A := (D.matrixIso I).toStarAlgHom.comp (D.diagHom e)

theorem embed_apply (a : E.A) :
    D.embed e a = D.matrixIso I (diagonal fun i => e i a) := rfl

theorem embed_trace (he : ∀ i a, D.tr (e i a) = E.tr a) (a : E.A) :
    (D.amp I).tr (D.embed e a) = E.tr a := by
  rw [D.embed_apply, D.ampTrace]
  simp only [trace, diag_apply, diagonal_apply_eq, map_sum, he, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

variable (E) in
theorem norm₂_preserved (φ : D.A →⋆ₐ[ℂ] E.A) (hp : ∀ a, E.tr (φ a) = D.tr a) (a : D.A) :
    ‖E.tr.toPreGNS (φ a)‖ = ‖D.tr.toPreGNS a‖ := by
  simp only [PositiveLinearMap.preGNS_norm_def, PositiveLinearMap.ofPreGNS_toPreGNS,
    ← map_star, ← map_mul, hp]

end Model
end SynchronousBinary.Tsirelson.Threshold
