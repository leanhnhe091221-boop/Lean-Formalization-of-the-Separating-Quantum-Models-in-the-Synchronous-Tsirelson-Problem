import SynchronousBinary.Tsirelson.EmbeddingTriple

/-! §17. Splitting the representation according to the two possible
images of the central scalar i. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000

namespace SynchronousBinary.Tsirelson.Orientation
open Filter MatrixAnalysis Corners SpectralTest
open scoped Topology ComplexConjugate

variable {B Γ : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [Monoid Γ]
variable {P J : B} {U : Γ → B}

def cut (P J : B) := (1/2 : ℂ) • (P + J)

def Sector (P : B) (U : Γ → B) : Prop :=
  IsStarProjection P ∧ U 1 = P ∧ (∀ u, Arrow P P (U u)) ∧
    (∀ u v, U (u*v) = U u * U v)

theorem sector_cut (h : Sector P U) (hs : star J = J) (hl : P * J = J)
    (hr : J * P = J) (hj : J * J = P) (hc : ∀ u, J * U u = U u * J) :
    Sector (cut P J) (fun u => cut P J * U u) := by
  obtain ⟨hp,h1,ha,hm⟩ := h
  have he : cut P J * cut P J = cut P J := by
    unfold cut
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,add_mul,mul_add,mul_add,
      hp.isIdempotentElem.eq,hl,hr,hj,add_comm J P,← two_smul ℂ,smul_smul]
    norm_num
  have hsa : star (cut P J) = cut P J := by
    unfold cut
    simp [star_add,hp.isSelfAdjoint.star_eq,hs]
  have hright : cut P J * P = cut P J := by
    unfold cut
    rw [smul_mul_assoc,add_mul,hp.isIdempotentElem.eq,hr]
  have hc' (u) : U u * cut P J = cut P J * U u := by
    unfold cut
    rw [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,(ha u).left,(ha u).right,hc]
  refine ⟨⟨he,hsa⟩,by dsimp only; rw [h1,hright],?_,?_⟩
  · intro u
    constructor
    · rw [← mul_assoc,he]
    · rw [mul_assoc,hc',←mul_assoc,he]
    · rw [star_mul,hsa,←mul_assoc,mul_assoc (cut P J) (U u), (ha u).range,hright,he]
    · rw [star_mul,hsa,←mul_assoc,mul_assoc (star (U u)),he,mul_assoc,
        ←hc',← mul_assoc,(ha u).initial]
      unfold cut
      rw [mul_smul_comm,mul_add,hp.isIdempotentElem.eq,hl]
  · intro u v
    dsimp only
    rw [hm,← mul_assoc,← mul_assoc,mul_assoc (cut P J) (U u) (cut P J),hc',←mul_assoc,he]

theorem central_split (h : Sector P U) (z : Γ) (hz : ∀ u, z*u=u*z)
    (hz2 : U (z*z) = -P) :
    let J := (-Complex.I) • U z
    Sector (cut P J) (fun u => cut P J * U u) ∧
      Sector (cut P (-J)) (fun u => cut P (-J) * U u) := by
  intro J
  have hzz : U z * U z = -P := (h.2.2.2 z z).symm.trans hz2
  have hstar : star (U z) = -U z := by
    have he := congrArg (fun x : B => star (U z) * x) hzz
    change star (U z) * (U z * U z) = star (U z) * -P at he
    rw [←mul_assoc,(h.2.2.1 z).initial,(h.2.2.1 z).left,mul_neg,(h.2.2.1 z).adjoint.right] at he
    simpa only [neg_neg] using congrArg Neg.neg he.symm
  have hs : star J = J := by
    unfold J
    rw [star_smul,star_neg,Complex.star_def,Complex.conj_I,neg_neg,hstar,smul_neg,neg_smul]
  have hl : P*J=J := by unfold J; rw [mul_smul_comm,(h.2.2.1 z).left]
  have hr : J*P=J := by unfold J; rw [smul_mul_assoc,(h.2.2.1 z).right]
  have hj : J*J=P := by
    unfold J
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,neg_mul_neg,Complex.I_mul_I,hzz,neg_one_smul,neg_neg]
  have hc (u) : J * U u = U u * J := by
    unfold J
    rw [smul_mul_assoc,mul_smul_comm,←h.2.2.2,←h.2.2.2,hz]
  exact ⟨sector_cut h hs hl hr hj hc, sector_cut h (by rw [star_neg,hs]) (by rw [mul_neg,hl])
    (by rw [neg_mul,hr]) (by rw [neg_mul_neg,hj]) (fun u => by rw [neg_mul,mul_neg,hc])⟩

end SynchronousBinary.Tsirelson.Orientation
