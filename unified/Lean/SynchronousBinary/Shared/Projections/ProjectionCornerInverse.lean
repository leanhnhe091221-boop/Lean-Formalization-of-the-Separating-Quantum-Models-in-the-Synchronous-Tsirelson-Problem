import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic.NoncommRing

/-! An inverse square root of a positive invertible compression. Invertibility
in the B corner is expressed equivalently by adjoining the identity on 1-B. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionCorner
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem corner_isUnit_iff (B b : A) (hB : IsStarProjection B)
    (hBb : B*b=b) (hbB : b*B=b) :
    IsUnit (b+(1-B)) ↔ ∃ C : A, B*C=C ∧ C*B=C ∧ b*C=B ∧ C*b=B := by
  constructor
  · rintro ⟨u,hu⟩
    have hc : Commute (b+(1-B)) B := by
      show (b+(1-B))*B=B*(b+(1-B))
      noncomm_ring [hB.isIdempotentElem.eq,hBb,hbB]
    have hci : Commute (↑u⁻¹ : A) B := (hu.symm ▸ hc).units_inv_left
    refine ⟨B*↑u⁻¹,?_,?_,?_,?_⟩
    · rw [←mul_assoc,hB.isIdempotentElem.eq]
    · rw [mul_assoc, hci.eq,←mul_assoc,hB.isIdempotentElem.eq]
    · have hh : (b+(1-B))*(↑u⁻¹:A)=1 := hu ▸ u.mul_inv
      have he := congrArg (fun z : A => B*z) hh
      simp only [←mul_assoc,mul_add,mul_sub,mul_one,hBb,hB.isIdempotentElem.eq,sub_self,zero_mul,add_zero] at he
      rwa [←mul_assoc,hbB]
    · have hh : (↑u⁻¹:A)*(b+(1-B))=1 := hu ▸ u.inv_mul
      have he := congrArg (fun z : A => z*B) hh
      simp only [mul_assoc,add_mul,sub_mul,one_mul,hbB,hB.isIdempotentElem.eq,sub_self,mul_zero,add_zero] at he
      rw [←hci.eq, mul_assoc,hBb]
      exact he
  · rintro ⟨C,hBC,hCB,hbC,hCb⟩
    exact ⟨⟨b+(1-B),C+(1-B),by noncomm_ring [hB.isIdempotentElem.eq,hBb,hbB,hBC,hCB,hbC,hCb],
      by noncomm_ring [hB.isIdempotentElem.eq,hBb,hbB,hBC,hCB,hbC,hCb]⟩,rfl⟩

theorem exists_inverse_sqrt (B D : A) (hB : IsStarProjection B) (hD : 0≤D)
    (hu : IsUnit (B*D*B+(1-B))) :
    ∃ L S : A, IsSelfAdjoint L ∧ L*S=1 ∧ S*L=1 ∧ Commute L B ∧
      Commute L (B*D*B) ∧ L*(B*D*B)*L=B := by
  let K := B*D*B+(1-B)
  have hb : 0≤B*D*B := by
    simpa only [hB.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg hD B
  have hK : 0≤K := add_nonneg hb (sub_nonneg.mpr hB.le_one)
  have hKB : Commute K B := by
    show (B*D*B+(1-B))*B=B*(B*D*B+(1-B))
    noncomm_ring [←mul_assoc,hB.isIdempotentElem.eq]
    simp only [mul_assoc,hB.isIdempotentElem.eq]
  let S := CFC.sqrt K
  have hSS : S*S=K := CFC.sqrt_mul_sqrt_self K hK
  have hS : IsSelfAdjoint S := (CFC.sqrt_nonneg K).isSelfAdjoint
  have hSB : Commute S B := hKB.cfcₙ_nnreal NNReal.sqrt
  obtain ⟨u,huS⟩ := (CFC.isUnit_sqrt_iff K hK).mpr hu
  change (↑u:A)=S at huS
  let L : A := ↑u⁻¹
  have hLS : L*S=1 := by change (↑u⁻¹:A)*S=1; rw [←huS]; exact u.inv_mul
  have hSL : S*L=1 := by change S*(↑u⁻¹:A)=1; rw [←huS]; exact u.mul_inv
  have hL : IsSelfAdjoint L := by
    have hs : star L*S=1 := by simpa only [star_mul,hS.star_eq,star_one] using congrArg star hSL
    change star L=L
    calc
      star L=star L*(S*L) := by rw [hSL,mul_one]
      _=(star L*S)*L := (mul_assoc _ _ _).symm
      _=L := by rw [hs,one_mul]
  have hLB : Commute L B := (huS.symm ▸ hSB).units_inv_left
  have hLK : Commute L K := by
    rw [←hSS]
    show L*(S*S)=(S*S)*L
    rw [←mul_assoc,hLS,one_mul,mul_assoc,hSL,mul_one]
  have hLb : Commute L (B*D*B) := by
    have h := hLK.sub_right ((Commute.one_right L).sub_right hLB)
    simpa only [K,add_sub_cancel_right] using h
  have hLKL : L*K*L=1 := by
    rw [←hSS,←mul_assoc,hLS,one_mul,hSL]
  have hbK : (B*D*B)=K*B := by
    dsimp [K]
    noncomm_ring [←mul_assoc,hB.isIdempotentElem.eq]
    simp only [mul_assoc,hB.isIdempotentElem.eq]
  refine ⟨L,S,hL,hLS,hSL,hLB,hLb,?_⟩
  calc
    L*(B*D*B)*L=L*K*(B*L) := by rw [hbK]; noncomm_ring
    _=L*K*(L*B) := by rw [←hLB.eq]
    _=(L*K*L)*B := (mul_assoc _ _ _).symm
    _=B := by rw [hLKL,one_mul]

end SynchronousBinary.ProjectionCorner
