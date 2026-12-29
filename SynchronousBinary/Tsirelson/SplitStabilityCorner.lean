import SynchronousBinary.Tsirelson.SplitStabilityAxes

/-! Off-diagonal compression and the Pauli relations in §5.1. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split.Stability
open SynchronousBinary.Tsirelson.Split.Cycle

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
  {τ : A →ₗ[ℝ] ℝ} {P U V X Y : A}

lemma half_projection (hu : IsSelfAdjoint U) (hU : U*U=1) :
    ∃ P : A, IsStarProjection P ∧ P-(1-P)=U := by
  refine ⟨(1/2:ℝ) • (1+U),⟨?_,?_⟩,?_⟩
  · change _ * _ = _
    simp only [smul_mul_assoc,mul_smul_comm,mul_add,add_mul,one_mul,mul_one,hU]
    module
  · change star _ = _
    simp only [star_smul,star_trivial,star_add,star_one,hu.star_eq]
  · module

omit [Algebra ℝ A] [StarModule ℝ A] in
lemma pauli_relations (hp : IsStarProjection P) (hPU : P-(1-P)=U)
    (hvp : star V * V = P) (hvq : V * star V = 1-P) (hV : (1-P)*V*P = V) :
    IsSelfAdjoint (V+star V) ∧ (V+star V)*(V+star V) = 1 ∧
    U*(V+star V) = -((V+star V)*U) := by
  have hVP : V*P=V := by
    calc
      V*P = (1-P)*V*P*P := by rw [hV]
      _ = V := by rw [mul_assoc, hp.isIdempotentElem.eq,hV]
  have hPV : P*V=0 := by
    rw [← hV, ← mul_assoc, ← mul_assoc, mul_sub, mul_one, hp.isIdempotentElem.eq,
      sub_self,zero_mul,zero_mul]
  have hPV' : P*star V = star V := by
    simpa only [star_mul,hp.isSelfAdjoint.star_eq] using congrArg star hVP
  have hVP' : star V*P = 0 := by
    simpa only [star_mul,hp.isSelfAdjoint.star_eq,star_zero] using congrArg star hPV
  have hVV : V*V = 0 := by
    calc
      V*V = V*P*V := by rw [hVP]
      _ = 0 := by rw [mul_assoc,hPV,mul_zero]
  have hVV' : star V*star V = 0 := by
    simpa only [star_mul,star_zero] using congrArg star hVV
  refine ⟨by simp [IsSelfAdjoint,add_comm],?_,?_⟩
  · rw [add_mul, mul_add, mul_add, hVV,hVV',hvp,hvq]
    abel
  · rw [← hPU]
    simp only [mul_add,add_mul,mul_sub,sub_mul,one_mul,mul_one,hPV,hVP,hPV',hVP']
    abel

def off (P D : A) := (1-P)*D*P
def blockDiag (P D : A) := D - (off P D + star (off P D))

omit [Algebra ℝ A] [StarModule ℝ A] in
lemma diag_eq (hp : IsStarProjection P) {D : A} (hd : IsSelfAdjoint D) :
    blockDiag P D = P*D*P + (1-P)*D*(1-P) := by
  simp only [blockDiag,off,star_mul,hp.isSelfAdjoint.star_eq,
    hp.one_sub.isSelfAdjoint.star_eq,hd.star_eq]
  noncomm_ring

lemma diag_err (hu : IsSelfAdjoint U) (hU : U*U=1)
    (hp : IsStarProjection P) (hPU : P-(1-P)=U) {D : A} (hd : IsSelfAdjoint D)
    (τ : A →ₗ[ℝ] ℝ) :
    err τ (blockDiag P D) = (1/2:ℝ)^2 * err τ (U*D+D*U) := by
  have he : blockDiag P D = (1/2:ℝ) • (U*(U*D+D*U)) := by
    rw [diag_eq hp hd,mul_add,← mul_assoc U U,hU,one_mul,← hPU]
    simp only [mul_sub,sub_mul,mul_one,one_mul,mul_assoc]
    module
  rw [he,err_smul,err_symm_left τ hu hU]

omit [Algebra ℝ A] [StarModule ℝ A] in
lemma corner_diag (hp : IsStarProjection P) {D : A} (hd : IsSelfAdjoint D) :
    P * blockDiag P D * P = P * D * P := by
  have hz : P*(1-P)=0 := by rw [mul_sub,mul_one,hp.isIdempotentElem.eq,sub_self]
  rw [diag_eq hp hd, mul_add, ← mul_assoc, ← mul_assoc P P, hp.isIdempotentElem.eq,
    ← mul_assoc P ((1-P)*D), ← mul_assoc P (1-P), hz, zero_mul, zero_mul, add_zero,
    mul_assoc, hp.isIdempotentElem.eq]

omit [StarModule ℝ A] in
lemma corner_defect (hp : IsStarProjection P) {D : A} (hd : IsSelfAdjoint D)
    (r : ℝ) :
    star (off P D) * off P D - r • P =
      P * (D*D - r • (1:A)) * P - P * D * (P * D * P) := by
  have hg : P*(r • (1:A))*P = r • P := by
    rw [mul_smul_comm,mul_one,smul_mul_assoc,hp.isIdempotentElem.eq]
  rw [mul_sub,sub_mul,hg]
  have hh : star (off P D) * off P D = P * D * (1-P) * D * P := by
    simp only [off,star_mul,hp.isSelfAdjoint.star_eq,hp.one_sub.isSelfAdjoint.star_eq,
      hd.star_eq,mul_assoc]
    rw [← mul_assoc (1-P) (1-P),hp.one_sub.isIdempotentElem.eq]
  rw [hh]
  noncomm_ring

end SynchronousBinary.Tsirelson.Split.Stability
