import SynchronousBinary.Shared.Projections.ProjectionRangeTraceIdentity
import Mathlib.Tactic.Abel

/-! Constructing the range projection and proving the sharp trace comparison. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionCorner
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem range_comparison (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0)
    (B D : A) (hB : IsStarProjection B) (hD : 0≤D)
    (hu : IsUnit (B*D*B+(1-B))) :
    ∃ a : A, IsStarProjection a ∧ a*(CFC.sqrt D*B)=CFC.sqrt D*B ∧
      (∃ C : A, (CFC.sqrt D*B)*C=a) ∧ τ a=τ B ∧
      τ (a*(1-D))≤τ (B*(1-D)) ∧
      (τ (a*(1-D))=τ (B*(1-D)) ↔ Commute B D) ∧
      (Commute B D → a=B) := by
  obtain ⟨L,S,hL,hLS,hSL,hLB,hLb,hLbL⟩ := exists_inverse_sqrt B D hB hD hu
  let T := CFC.sqrt D*B
  let W := T*L
  let V := (1-B)*D*B*L
  let a := W*star W
  obtain ⟨hWW,ht,herr⟩ := range_trace_identity τ htr B D L hB hD hL hLb hLbL
  change star W*W=B at hWW
  change τ a=τ B at ht
  change τ (B*(1-D))-τ (a*(1-D))=τ (star V*V) at herr
  have hWB : W*B=W := by
    change (CFC.sqrt D*B*L)*B=CFC.sqrt D*B*L
    calc
      (CFC.sqrt D*B*L)*B=CFC.sqrt D*(B*(L*B)) := by simp only [mul_assoc]
      _=CFC.sqrt D*(B*(B*L)) := by rw [hLB.eq]
      _=CFC.sqrt D*B*L := by rw [←mul_assoc B,hB.isIdempotentElem.eq,mul_assoc]
  have hWS : W*S=T := by dsimp [W]; rw [mul_assoc,hLS,mul_one]
  have ha : IsStarProjection a := by
    constructor
    · change (W*star W)*(W*star W)=W*star W
      rw [mul_assoc,←mul_assoc (star W),hWW,←mul_assoc,hWB]
    · change star (W*star W)=W*star W
      simp
  have haT : a*T=T := by
    rw [←hWS]
    change (W*star W)*(W*S)=W*S
    rw [mul_assoc,←mul_assoc (star W),hWW,←mul_assoc,hWB]
  have hnonneg : 0≤τ (star V*V) := τ.map_nonneg (star_mul_self_nonneg V)
  have hdefect : τ (a*(1-D))=τ (B*(1-D)) ↔ V=0 := by
    constructor
    · intro he
      apply hfaith V
      rw [he,sub_self] at herr
      exact herr.symm
    · intro he
      rw [he,star_zero,mul_zero,map_zero] at herr
      exact (sub_eq_zero.mp herr).symm
  have hcomm : V=0 ↔ Commute B D := by
    constructor
    · intro hv
      have hh := congrArg (fun z : A => z*S) hv
      change ((1-B)*D*B*L)*S=0*S at hh
      rw [mul_assoc,hLS,mul_one,zero_mul,sub_mul,one_mul,sub_mul] at hh
      have hd : D*B=B*D*B := sub_eq_zero.mp hh
      have hs : B*D=B*D*B := by
        simpa only [star_mul,hB.isSelfAdjoint.star_eq,hD.isSelfAdjoint.star_eq,mul_assoc] using congrArg star hd
      exact hs.trans hd.symm
    · intro hc
      change ((1-B)*D*B)*L=0
      have hh : (1-B)*D*B=0 := by
        rw [mul_assoc,←hc.eq,←mul_assoc,sub_mul,one_mul,hB.isIdempotentElem.eq,sub_self,zero_mul]
      rw [hh,zero_mul]
  refine ⟨a,ha,haT,⟨L*star W,by change T*(L*star W)=(T*L)*star W; exact (mul_assoc T L (star W)).symm⟩,
    ht,sub_nonneg.mp (herr ▸ hnonneg),hdefect.trans hcomm,?_⟩
  intro hc
  have hRB : Commute (CFC.sqrt D) B := hc.symm.cfcₙ_nnreal NNReal.sqrt
  have hBT : B*T=T := by
    dsimp [T]
    rw [←mul_assoc,←hRB.eq,mul_assoc,hB.isIdempotentElem.eq]
  have hBa : B*a=a := by
    change B*((T*L)*star W)=(T*L)*star W
    rw [←mul_assoc,←mul_assoc,hBT]
  have hab : a≤B := (ha.le_iff_mul_eq_right hB).mpr hBa
  have hp : IsStarProjection (B-a) := (ha.le_iff_sub hB).mp hab
  have hz : B-a=0 := hfaith (B-a) (by
    rw [hp.isSelfAdjoint.star_eq,hp.isIdempotentElem.eq,map_sub,ht,sub_self])
  exact (sub_eq_zero.mp hz).symm

end SynchronousBinary.ProjectionCorner
