import SynchronousBinary.Tsirelson.AffineRounding
import SynchronousBinary.FourCStarTrace

/-! Two overlapping tilted binary tests for Corollary 7.6, following the
construction of S. Beigi, Quantum 5 (2021), 389, §3, with ratio 1/2.
Only a sum-of-squares identity on the state and a dimension argument are
needed, not a general self-testing theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
namespace SynchronousBinary.Tsirelson.Binary
open GrowthAnalysis QuantumCorrelations CommutingStrategy
open scoped TensorProduct ComplexOrder InnerProductSpace
variable {ι : Type}
namespace Tilt
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Op (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

structure Sign (A : Op H) : Prop where
  sa : IsSelfAdjoint A
  sq : A*A = 1

def reflect (P : Op H) := P+P-1
def answer (A : Op H) := (1/2 : ℝ) • (A+1)

theorem reflect_sign {P : Op H} (hp : IsStarProjection P) : Sign (reflect P) := by
  refine ⟨(hp.isSelfAdjoint.add hp.isSelfAdjoint).sub (IsSelfAdjoint.one _),?_⟩
  unfold reflect
  noncomm_ring [hp.isIdempotentElem.eq]

omit [CompleteSpace H] in
lemma reflect_answer (A : Op H) : reflect (answer A) = A := by
  unfold reflect answer
  module

theorem Sign.projection {A : Op H} (h : Sign A) : IsStarProjection (answer A) := by
  refine isStarProjection_iff'.mpr ⟨?_,(IsSelfAdjoint.all _).smul (h.sa.add (IsSelfAdjoint.one _))⟩
  simp only [answer,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,h.sq,one_mul,mul_one]
  module

def plus (B C : Op H) : Op H := (Real.sqrt 41 / 10) • (B+C)
def minus (B C : Op H) : Op H := (Real.sqrt 41 / 8) • (B-C)

structure Test (A U Z W : Op H) : Prop where
  a : Sign A
  u : Sign U
  z : IsSelfAdjoint Z
  w : IsSelfAdjoint W
  az : Commute A Z
  aw : Commute A W
  uz : Commute U Z
  uw : Commute U W
  anti : Z*W + W*Z = 0
  squares : (25:ℝ) • (Z*Z) + (16:ℝ) • (W*W) = (41:ℝ) • (1 : Op H)

variable {A U B C Z W : Op H}

theorem of_signs (ha : Sign A) (hu : Sign U) (hb : Sign B) (hc : Sign C)
    (hab : Commute A B) (hac : Commute A C) (hub : Commute U B) (huc : Commute U C) :
    Test A U (plus B C) (minus B C) := by
  refine ⟨ha,hu,(IsSelfAdjoint.all _).smul (hb.sa.add hc.sa),
    (IsSelfAdjoint.all _).smul (hb.sa.sub hc.sa),
    (hab.add_right hac).smul_right _,(hab.sub_right hac).smul_right _,
    (hub.add_right huc).smul_right _,(hub.sub_right huc).smul_right _,?_,?_⟩
  · simp only [plus,minus,smul_mul_assoc,mul_smul_comm,mul_sub,sub_mul,add_mul,mul_add,
      hb.sq,hc.sq]
    module
  have h₁ : 25 * ((Real.sqrt 41 / 10)*(Real.sqrt 41 / 10)) = (41:ℝ)/4 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 41 by norm_num)]
  have h₂ : 16 * ((Real.sqrt 41 / 8)*(Real.sqrt 41 / 8)) = (41:ℝ)/4 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 41 by norm_num)]
  simp only [plus,minus,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [h₁,h₂]
  simp only [mul_sub,sub_mul,add_mul,mul_add,hb.sq,hc.sq]
  module

def eval (x : H) : Op H →ₗ[ℝ] ℝ := (FourGraded.realTrace (vectorState x)).toLinearMap

lemma eval_eq (x : H) (P : Op H) : eval x P = (inner ℂ x (P x)).re := rfl
lemma eval_one {x : H} (hx : ‖x‖ = 1) : eval x 1 = 1 :=
  congrArg Complex.re (vectorState_one x hx)

def defectOp (U Z W : Op H) : Op H :=
  (5:ℝ) • (1 : Op H) - (3:ℝ) • Z - (4:ℝ) • (U * W)

lemma Test.square_identity (h : Test A U Z W) :
    (16:ℝ) • ((A-Z)*(A-Z)) + defectOp U Z W * defectOp U Z W =
      (82:ℝ) • (1 : Op H) - (32:ℝ) • (A*Z) - (30:ℝ) • Z - (40:ℝ) • (U*W) := by
  have hu : U*W*(U*W) = W*W := by
    rw [mul_assoc,← mul_assoc W,← h.uw.eq,← mul_assoc,← mul_assoc,h.u.sq,one_mul]
  have hz : Z*(U*W) = -(U*W*Z) := by
    rw [← mul_assoc,← h.uz.eq,mul_assoc,eq_neg_of_add_eq_zero_left h.anti,mul_neg,mul_assoc]
  calc
    _ = (41:ℝ) • (1 : Op H) + ((25:ℝ) • (Z*Z) + (16:ℝ) • (W*W)) -
        (32:ℝ) • (A*Z) - (30:ℝ) • Z - (40:ℝ) • (U*W) := by
      simp only [defectOp,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,
        h.a.sq,← h.az.eq,hu,hz]
      module
    _ = _ := by rw [h.squares]; module

def Perfect (A U Z W : Op H) (x : H) : Prop := A x = Z x ∧ defectOp U Z W x = 0

theorem Test.perfect_iff (h : Test A U Z W) {x : H} (hx : ‖x‖ = 1) :
    Perfect A U Z W x ↔
      82 - 32 * eval x (A*Z) - 30 * eval x Z - 40 * eval x (U*W) = 0 := by
  have huw : IsSelfAdjoint (U*W) := by
    rw [IsSelfAdjoint,star_mul,h.u.sa.star_eq,h.w.star_eq,h.uw.eq]
  have hs : IsSelfAdjoint (defectOp U Z W) :=
    (((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)).sub
      ((IsSelfAdjoint.all _).smul h.z)).sub
        ((IsSelfAdjoint.all _).smul huw)
  have he := congrArg (eval x) h.square_identity
  simp only [map_add,map_sub,map_smul,smul_eq_mul,eval_one hx,mul_one] at he
  have e₁ : eval x ((A-Z)*(A-Z)) = ‖A x - Z x‖^2 := state_square x _ (h.a.sa.sub h.z)
  have e₂ : eval x (defectOp U Z W * defectOp U Z W) = ‖defectOp U Z W x‖^2 :=
    state_square x _ hs
  rw [e₁,e₂] at he
  rw [← he]
  constructor
  · rintro ⟨h₁,h₂⟩
    simp [h₁,h₂]
  · intro h₀
    have hz := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp h₀
    simpa [Perfect,sub_eq_zero] using hz

end Tilt
end SynchronousBinary.Tsirelson.Binary
