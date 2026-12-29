import SynchronousBinary.Tsirelson.TiltOperators

/-! The two perfect-test equations give explicit operators on Bob's side
for both Alice observables on the state. A zero mixed expectation forces
the corresponding product to kill the state. -/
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
variable {A U Z W : Op H} {x : H}

omit [CompleteSpace H] in
lemma exchange {P Q : Op H} (h : Commute P Q) (y : H) : P (Q y) = Q (P y) :=
  congrArg (fun T : Op H => T y) h.eq

lemma Sign.twice (h : Sign A) (y : H) : A (A y) = y :=
  congrArg (fun T : Op H => T y) h.sq

def mirror (Z W : Op H) : Op H :=
  (1/4:ℝ) • (((5:ℝ) • (1 : Op H) + (3:ℝ) • Z)*W)

omit [CompleteSpace H] in
lemma mirror_comm {T : Op H} (hz : Commute T Z) (hw : Commute T W) :
    Commute T (mirror Z W) :=
  ((((Commute.one_right T).smul_right _).add_right (hz.smul_right _)).mul_right hw).smul_right _

lemma Test.twice (h : Test A U Z W) (hp : Perfect A U Z W x) : Z (Z x) = x := by
  rw [← hp.1,← exchange h.az,← hp.1,h.a.twice]

lemma Test.mirror_eq (h : Test A U Z W) (hp : Perfect A U Z W x) : U x = mirror Z W x := by
  have he : (5:ℝ) • x - (3:ℝ) • Z x = (4:ℝ) • U (W x) := sub_eq_zero.mp hp.2
  have h1 := congrArg U he
  have hU (c : ℝ) (y : H) : U (c • y) = c • U y := by rw [← Complex.coe_smul,map_smul,Complex.coe_smul]
  have hZ (c : ℝ) (y : H) : Z (c • y) = c • Z y := by rw [← Complex.coe_smul,map_smul,Complex.coe_smul]
  simp only [map_sub,hU,h.u.twice] at h1
  have h2 := congrArg Z h1
  simp only [map_sub,hZ,← exchange h.uz,h.twice hp] at h2
  change _ = (1/4:ℝ) • ((5:ℝ) • W x + (3:ℝ) • Z (W x))
  calc
    U x = (1/16:ℝ) • ((5:ℝ) • ((5:ℝ) • U x - (3:ℝ) • U (Z x)) +
        (3:ℝ) • ((5:ℝ) • U (Z x) - (3:ℝ) • U x)) := by module
    _ = _ := by rw [h1,h2]; module

lemma Test.anti_mirror (h : Test A U Z W) : Z * mirror Z W = -(mirror Z W * Z) := by
  have hz : Commute Z ((5:ℝ) • (1 : Op H) + (3:ℝ) • Z) :=
    ((Commute.one_right Z).smul_right _).add_right ((Commute.refl Z).smul_right _)
  rw [mirror,mul_smul_comm,← mul_assoc,hz.eq,mul_assoc,eq_neg_of_add_eq_zero_left h.anti,
    mul_neg,smul_neg,smul_mul_assoc,mul_assoc]

lemma Test.flip (h : Test A U Z W) (hp : Perfect A U Z W x) : A (U x) = -U (A x) := by
  rw [h.mirror_eq hp,exchange (mirror_comm h.az h.aw),hp.1,exchange h.uz,h.mirror_eq hp]
  have e := congrArg (fun T : Op H => T x) h.anti_mirror
  change Z (mirror Z W x) = -(mirror Z W (Z x)) at e
  rw [e,neg_neg]

lemma zero_product {D : Op H} (ha : Sign A) (hd : IsSelfAdjoint D) (hc : Commute A D)
    (hs : D (D x) = x) (h : eval x ((1-A)*(1-D)) = 0) : (1-A) ((1-D) x) = 0 := by
  let P := 1-A
  let R := 1-D
  have hP := (IsSelfAdjoint.one _).sub ha.sa
  have hR := (IsSelfAdjoint.one _).sub hd
  have hpr : Commute P R :=
    (Commute.one_left _).sub_left ((Commute.one_right _).sub_right hc)
  have sa : IsSelfAdjoint (P*R) := by
    rw [IsSelfAdjoint,star_mul,hP.star_eq,hR.star_eq,hpr.eq]
  have hh : P*P = P+P := by
    simp only [P,sub_mul,mul_sub,one_mul,mul_one,ha.sq]
    abel
  have hh' : R (R x) = R x + R x := by
    simp only [R,sub_apply,one_apply_eq_self,map_sub,hs]
    abel
  have he : ((P*R)*(P*R)) x = (P*R) x + (P*R) x + ((P*R) x + (P*R) x) := by
    rw [mul_assoc,← mul_assoc R,← hpr.eq,← mul_assoc,← mul_assoc,hh,add_mul,add_mul]
    change P (R (R x)) + P (R (R x)) = _
    rw [hh',map_add]
    rfl
  have heval : eval x ((P*R)*(P*R)) = ‖(P*R) x‖^2 := state_square x _ sa
  change (inner ℂ x ((P*R) x)).re = 0 at h
  rw [eval_eq,he,inner_add_right,inner_add_right,Complex.add_re,Complex.add_re,h] at heval
  have hz : (P*R) x = 0 := norm_eq_zero.mp (by nlinarith only [heval])
  exact hz

end Tilt
end SynchronousBinary.Tsirelson.Binary
