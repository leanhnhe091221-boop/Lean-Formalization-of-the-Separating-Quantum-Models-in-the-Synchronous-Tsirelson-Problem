import SynchronousBinary.Tsirelson.RigidAlgebraicResolution

/-! Edge columns over the algebraic error quotient. At the endpoint, the
square-norm argument for a C⋆-algebra is replaced by spectral exclusion. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid
namespace LinearRepair
variable {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A] {n : ℕ}

structure Realizes (p : Pair (Site n)) (S T : A) (P : Site n → A) : Prop where
  spec : Partition p.x (p.u • S + p.v • T) P
  adj : IsSelfAdjoint S
  sq : S*S = 1
  sq' : T*T = 1
  endpoint : p.x p.endpt ≠ 0

end LinearRepair
namespace Pair
variable {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A] {n : ℕ}
variable (p : Pair (Site n)) (S : A) (P : Site n → A)

def columnError (i : Site n) := S*P i - p.f i • P i
def edgeColumn (i : Site n) := (p.g i)⁻¹ • p.columnError S P i

end Pair
namespace LinearRepair
variable {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A] {n : ℕ}

namespace Realizes
variable {p : Pair (Site n)} {S T : A} {P : Site n → A} (r : Realizes p S T P)
include r

lemma reflected (i : Site n) :
    (p.u • S + p.v • T) * p.columnError S P i = (-p.x i) • p.columnError S P i := by
  let D := p.u • S + p.v • T
  have hd : D * P i = p.x i • P i := r.spec.eig i
  have h := congrArg (fun Z : A => Z * P i) (pair_anticommutator r.sq r.sq' p.u p.v D rfl)
  change p.u • (D*S + S*D) * P i = (D*D + (p.u^2-p.v^2) • (1:A)) * P i at h
  rw [smul_mul_assoc,add_mul,mul_assoc,mul_assoc S,hd,mul_smul_comm,add_mul (D*D),
    mul_assoc D D,hd,mul_smul_comm,hd,smul_mul_assoc,one_mul] at h
  change D * (S*P i - p.f i • P i) = (-p.x i) • (S*P i - p.f i • P i)
  rw [mul_sub,mul_smul_comm,hd]
  apply smul_right_injective A p.hu.ne'
  calc
    _ = p.u • (D*(S*P i) + p.x i • (S*P i)) -
      (p.u*p.x i*p.f i) • P i - (p.u*p.x i) • (S*P i) := by module
    _ = _ := by
      rw [h]
      have hi := p.diag_formula i
      calc
        _ = (-p.u*p.x i) • (S*P i) +
          ((p.x i ^ 2 + p.u ^ 2 - p.v ^ 2) - p.u*p.x i*p.f i) • P i := by module
        _ = _ := by rw [← hi]; module

lemma off (i : Site n) : P i * p.columnError S P i = 0 := by
  have hn : p.x i ≠ 0 := by
    by_cases e : i = p.endpt
    · rw [e]; exact r.endpoint
    exact p.interior_ne_zero e
  exact r.spec.annihilate (r.reflected i) i (by intro e; apply hn; linarith)

lemma by_flip {i : Site n} (hi : i ≠ p.endpt) :
    P (p.flip i) * p.columnError S P i = p.columnError S P i := by
  apply r.spec.support
  rw [p.reflect i hi]
  exact r.reflected i

lemma adjoint_sq (i : Site n) : star (p.columnError S P i) * p.columnError S P i = p.g i ^ 2 • P i := by
  have hpp := (r.spec.proj i).isIdempotentElem.eq
  have hps : P i * (S * P i) = p.f i • P i := by
    have h := r.off i
    rw [Pair.columnError,mul_sub,mul_smul_comm,hpp,sub_eq_zero] at h
    exact h
  calc
    _ = P i * (S * p.columnError S P i) - p.f i • (P i * p.columnError S P i) := by
      rw [Pair.columnError,star_sub,star_mul,star_smul,star_trivial (p.f i),r.adj.star_eq,
        (r.spec.proj i).isSelfAdjoint.star_eq,sub_mul,smul_mul_assoc,mul_assoc]
    _ = _ := by
      rw [r.off,smul_zero,sub_zero,Pair.columnError,mul_sub,← mul_assoc,r.sq,one_mul,
        mul_smul_comm,mul_sub,hpp,mul_smul_comm,hps]
      have h : p.g i ^ 2 = 1 - p.f i ^ 2 := by linarith only [p.circle i]
      rw [h]; module

lemma endpoint_zero : p.columnError S P p.endpt = 0 := by
  calc
    _ = ∑ j, P j * p.columnError S P p.endpt := by rw [← Finset.sum_mul,r.spec.sum,one_mul]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply r.spec.annihilate (r.reflected p.endpt)
      by_cases he : i = p.endpt
      · rw [he]; intro h; apply r.endpoint; linarith
      intro h
      apply p.not_end i he
      rw [h,p.outer]
      have hsign : p.sign = 1 ∨ p.sign = -1 :=
        sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [p.unit_sign,one_pow])
      rcases hsign with h | h
      · right; left; rw [h,one_mul]
      · right; right; right; rw [h,neg_one_mul,sub_eq_add_neg]

lemma cross {i : Site n} (hi : i ≠ p.endpt) :
    p.columnError S P i = P (p.flip i) * S * P i := by
  have hn : p.flip i ≠ i := fun h => hi ((p.fixed i).mp h)
  calc
    _ = P (p.flip i) * p.columnError S P i := (r.by_flip hi).symm
    _ = _ := by rw [Pair.columnError,mul_sub,mul_smul_comm,r.spec.ortho hn,smul_zero,
      sub_zero,mul_assoc]

lemma flip_adj {i : Site n} (hi : i ≠ p.endpt) :
    star (p.columnError S P i) = p.columnError S P (p.flip i) := by
  have hn : p.flip i ≠ p.endpt := fun he => hi (by rw [← p.inv i,he,p.flip_endpt])
  rw [r.cross hi,r.cross hn,p.inv,star_mul,star_mul,r.adj.star_eq,
    (r.spec.proj i).isSelfAdjoint.star_eq,(r.spec.proj (p.flip i)).isSelfAdjoint.star_eq,
    mul_assoc]

lemma initial {i : Site n} (hi : i ≠ p.endpt) :
    star (p.edgeColumn S P i) * p.edgeColumn S P i = P i := by
  rw [Pair.edgeColumn,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,r.adjoint_sq,
    smul_smul,smul_smul,← pow_two,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (p.g_pos hi).ne'),one_smul]

lemma adjoint {i : Site n} (hi : i ≠ p.endpt) :
    star (p.edgeColumn S P i) = p.edgeColumn S P (p.flip i) := by
  rw [Pair.edgeColumn,star_smul,star_trivial,r.flip_adj hi,Pair.edgeColumn,p.g_flip]

lemma final {i : Site n} (hi : i ≠ p.endpt) :
    p.edgeColumn S P i * star (p.edgeColumn S P i) = P (p.flip i) := by
  have hn : p.flip i ≠ p.endpt := fun he => hi (by rw [← p.inv i,he,p.flip_endpt])
  have h := r.initial hn
  rwa [← r.adjoint hi,star_star] at h

lemma right (i : Site n) : p.edgeColumn S P i * P i = p.edgeColumn S P i := by
  rw [Pair.edgeColumn,Pair.columnError,smul_mul_assoc,sub_mul,mul_assoc,
    smul_mul_assoc,(r.spec.proj i).isIdempotentElem.eq]

lemma U_eq (i : Site n) : p.g i • p.edgeColumn S P i = p.columnError S P i := by
  by_cases e : i = p.endpt
  · rw [e,p.g_endpt,zero_smul,r.endpoint_zero]
  rw [Pair.edgeColumn,smul_smul,mul_inv_cancel₀ (p.g_pos e).ne',one_smul]

end Realizes
end LinearRepair
end SynchronousBinary.Tsirelson.Rigid
