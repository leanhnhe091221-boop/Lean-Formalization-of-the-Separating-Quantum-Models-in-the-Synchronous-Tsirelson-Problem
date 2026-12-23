import SynchronousBinary.Eight.Clocks.ClockCommonNegativePart
import Mathlib.Analysis.CStarAlgebra.Projection

/-! Saturation of the trace bound forces the residual projection into the endpoint. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem trace_range_saturation (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (P Z L : A) (hP : IsStarProjection P) (hZ : IsStarProjection Z)
    (hPZ : P≤Z) (hL : L≤1) (b d : ℂ)
    (ht : τ Z=τ P+d) (hw : τ (Z*L)=b+d) (hle : τ (P*L)≤b) :
    τ (P*L)=b ∧ ∃ R : A, IsStarProjection R ∧ Z=P+R ∧ P*R=0 ∧
      τ R=d ∧ L*R=R := by
  have hPZm := (hP.le_iff_mul_eq_left hZ).mp hPZ
  let R := Z-P
  have hR : IsStarProjection R := hP.sub_of_mul_eq_left hZ hPZm
  have htR : τ R=d := by dsimp [R]; rw [map_sub,ht]; abel
  have hz : Z=P+R := by dsimp [R]; abel
  have hPR : P*R=0 := by dsimp [R]; rw [mul_sub,hPZm,hP.isIdempotentElem.eq,sub_self]
  have hp := trace_positive_product τ htr R (1-L) hR.nonneg (sub_nonneg.mpr hL)
  have hRL : τ (R*L)≤τ R := by
    rw [mul_sub,mul_one,map_sub] at hp
    exact sub_nonneg.mp hp
  have hsum : τ (P*L)+τ (R*L)=b+d := by rw [←map_add,←add_mul,←hz,hw]
  have he : τ (P*L)=b := by
    apply le_antisymm hle
    apply (add_le_add_iff_right d).mp
    calc
      b+d=τ (P*L)+τ (R*L) := hsum.symm
      _≤τ (P*L)+d := add_le_add le_rfl (htR ▸ hRL)
  have hRLt : τ (R*L)=d := by
    rw [he] at hsum
    exact add_left_cancel hsum
  have hzero : τ (R*(1-L))=0 := by rw [mul_sub,mul_one,map_sub,htR,hRLt,sub_self]
  have hs : CFC.sqrt (1-L)*R=0 := by
    apply hf
    calc
      _=τ (R*(1-L)*R) := by
        rw [star_mul,hR.isSelfAdjoint.star_eq,(CFC.sqrt_nonneg (1-L)).isSelfAdjoint.star_eq]
        congr 1
        calc
          _=R*(CFC.sqrt (1-L)*CFC.sqrt (1-L))*R := by noncomm_ring
          _=_ := by rw [CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hL)]
      _=0 := by rw [htr,←mul_assoc,hR.isIdempotentElem.eq,hzero]
  have hLR : L*R=R := by
    have hprod : (1-L)*R=0 := by
      rw [←CFC.sqrt_mul_sqrt_self (1-L) (sub_nonneg.mpr hL),mul_assoc,hs,mul_zero]
    rw [sub_mul,one_mul,sub_eq_zero] at hprod
    exact hprod.symm
  exact ⟨he,R,hR,hz,hPR,htR,hLR⟩

end SynchronousBinary.ProjectionDifference
