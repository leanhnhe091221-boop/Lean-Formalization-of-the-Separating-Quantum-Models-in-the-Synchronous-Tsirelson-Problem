import SynchronousBinary.Shared.Projections.ProjectionCornerInverse
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Tactic.Abel

/-! The range-comparison trace defect is an actual star-square. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionCorner
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem range_trace_identity (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (B D L : A) (hB : IsStarProjection B) (hD : 0≤D) (hL : IsSelfAdjoint L)
    (hLb : Commute L (B*D*B)) (hLbL : L*(B*D*B)*L=B) :
    let W := CFC.sqrt D*B*L
    let V := (1-B)*D*B*L
    star W*W=B ∧ τ (W*star W)=τ B ∧
      τ (B*(1-D))-τ ((W*star W)*(1-D))=τ (star V*V) := by
  dsimp only
  have hBB (z : A) : B*(B*z)=B*z := by rw [←mul_assoc,hB.isIdempotentElem.eq]
  have hR := (CFC.sqrt_nonneg D).isSelfAdjoint.star_eq
  have hRR := CFC.sqrt_mul_sqrt_self D hD
  have hWW : star (CFC.sqrt D*B*L)*(CFC.sqrt D*B*L)=B := by
    rw [star_mul,star_mul,hL.star_eq,hB.isSelfAdjoint.star_eq,hR]
    calc
      _=L*(B*(CFC.sqrt D*CFC.sqrt D)*B)*L := by noncomm_ring
      _=B := by rw [hRR,hLbL]
  have hτW : τ ((CFC.sqrt D*B*L)*star (CFC.sqrt D*B*L))=τ B := by rw [htr,hWW]
  have hbb : L*((B*D*B)*(B*D*B))*L=B*D*B := by
    calc
      _=(L*(B*D*B))*((B*D*B)*L) := by noncomm_ring
      _=(L*(B*D*B))*(L*(B*D*B)) := by rw [←hLb.eq]
      _=(L*(B*D*B)*L)*(B*D*B) := (mul_assoc _ _ _).symm
      _=B*D*B := by rw [hLbL]; simp only [←mul_assoc,hB.isIdempotentElem.eq]
  have hV : star ((1-B)*D*B*L)*((1-B)*D*B*L)=
      star (CFC.sqrt D*B*L)*D*(CFC.sqrt D*B*L)-(B*D*B) := by
    rw [star_mul,star_mul,star_mul,star_sub,star_one,hB.isSelfAdjoint.star_eq,
      hD.isSelfAdjoint.star_eq,hL.star_eq]
    rw [star_mul,star_mul,hL.star_eq,hB.isSelfAdjoint.star_eq,hR]
    calc
      _=L*(B*D*D*B)*L-L*((B*D*B)*(B*D*B))*L := by noncomm_ring [hBB]
      _=L*(B*(CFC.sqrt D*CFC.sqrt D)*D*B)*L-(B*D*B) := by rw [hRR,hbb]
      _=_ := by
        have hc : Commute (CFC.sqrt D) D := (Commute.refl D).cfcₙ_nnreal NNReal.sqrt
        have hc' (z : A) : CFC.sqrt D*(D*z)=D*(CFC.sqrt D*z) := by rw [←mul_assoc,hc.eq,mul_assoc]
        noncomm_ring [hc']
  have hb : τ (B*D*B)=τ (B*D) := by
    rw [htr (B*D) B,←mul_assoc,hB.isIdempotentElem.eq]
  refine ⟨hWW,hτW,?_⟩
  rw [hV,map_sub,hb,htr (star (CFC.sqrt D*B*L)*D) (CFC.sqrt D*B*L),←mul_assoc]
  simp only [mul_sub,mul_one,map_sub,hτW]
  abel

end SynchronousBinary.ProjectionCorner
