import SynchronousBinary.Shared.Projections.ProjectionCornerInverse
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Module

/-! The clock recurrence's positive gap gives the required corner inverse. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionCorner
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem corner_isUnit_of_gap (B b : A) (hB : IsStarProjection B)
    (c : ℝ) (hc : 0<c) (hgap : c • B≤b) : IsUnit (b+(1-B)) := by
  let k := min c 1
  have hk : 0<k := lt_min hc zero_lt_one
  have hkB : k • B≤b := (smul_le_smul_of_nonneg_right (min_le_left c 1) hB.nonneg).trans hgap
  have hkC : k • (1-B)≤1-B := by
    simpa only [one_smul] using smul_le_smul_of_nonneg_right (min_le_right c 1) hB.one_sub.nonneg
  have hbound : k • (1:A)≤b+(1-B) := by
    have hh := add_le_add hkB hkC
    simpa only [←smul_add,add_sub_cancel] using hh
  exact CStarAlgebra.isUnit_of_le (k • (1:A)) hbound (IsStrictlyPositive.smul hk isStrictlyPositive_one)

theorem clock_corner_isUnit (E X B : A) (hE : IsStarProjection E)
    (hB : IsStarProjection B) (hBE : B≤E) (r : ℝ) (hr : 1<r)
    (hgap : X+r • B≤(2:ℝ) • E) :
    IsUnit (B*(1-X)*B+(1-B)) := by
  have hEB : E*B=B := (hB.le_iff_mul_eq_right hE).mp hBE
  have hBE' : B*E=B := (hB.le_iff_mul_eq_left hE).mp hBE
  have hh := star_left_conjugate_le_conjugate hgap B
  simp only [hB.isSelfAdjoint.star_eq,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
    hB.isIdempotentElem.eq,hBE'] at hh
  apply corner_isUnit_of_gap B (B*(1-X)*B) hB (r-1) (sub_pos.mpr hr)
  apply sub_nonneg.mp
  have hpos := sub_nonneg.mpr hh
  convert hpos using 1
  rw [mul_sub,mul_one,sub_mul,hB.isIdempotentElem.eq]
  module

end SynchronousBinary.ProjectionCorner
