import SynchronousBinary.Tsirelson.WordRotation

/-! Matched units in the perturbation and in the unperturbed form. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Rotation
open Matrix Rigid Response Physical Shift
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {w : Weights n} {T : Gen n}

lemma direct_perturb (h : Rules w T) (u v z : ℝ) {a b : Site n} (hab : a ≠ b) :
    (perturb w u v z).derivative (realS w) (Z w T (unitAt a b)) =
      let G' := (w.x a - w.x b)⁻¹ • bracket (unitAt a b) w.G
      v • G' + z • (w.H * G' + G' * w.H) := by
  have hz : (perturb w u v z).diffPair (Z w T (unitAt a b)) 0 1 = 0 := by
    simp [Parameters.diffPair,Z,h.unit _ hab,bracket]
  have hg : (perturb w u v z).diffPair (Z w T (unitAt a b)) 2 3 =
      (w.x a - w.x b)⁻¹ • bracket (unitAt a b) w.G := by
    change w.w • Z w T _ 2 - w.z • Z w T _ 3 = _
    simp only [Z,h.unit _ hab,show ¬(2:Fin 4).val < 2 by decide,
      show ¬(3:Fin 4).val < 2 by decide,if_false,bracket,
      show w.G = w.w • realS w 2 - w.z • realS w 3 from rfl,
      sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm]
    module
  unfold Parameters.derivative
  simp only [hz,hg]
  simp only [perturb,smul_zero,zero_smul,zero_mul,mul_zero,add_zero,zero_add]
  rfl

lemma sandwich (A B : Rigid.Mat n) (a b : Site n) :
    (A * unitAt a b * B) a b = A a a * B b b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · rw [unitAt,mul_single_apply_same,mul_one]
  · intro j _ hj
    rw [unitAt,mul_single_apply_of_ne _ a b a j hj,zero_mul]

lemma mixed_entry (w : Weights n) (a b : Site n) :
    (w.H * bracket (unitAt a b) w.G + bracket (unitAt a b) w.G * w.H) a b =
      (w.H a a + w.H b b) * (w.G b b - w.G a a) := by
  rw [bracket,mul_sub,sub_mul, Matrix.add_apply,Matrix.sub_apply,Matrix.sub_apply,
    ← mul_assoc w.H w.G, mul_assoc (unitAt a b),← mul_assoc w.H,sandwich,sandwich]
  simp only [unitAt,mul_single_apply_same,single_mul_apply_same,w.HG_diag,w.GH_diag,
    one_mul,mul_one]
  ring

lemma pair_perturb (h : Rules w T) (u v z : ℝ) {a b : Site n} (hab : a ≠ b) :
    raw w T (perturb w u v z) (unitAt a b) (unitAt b a) =
      let r := w.x a - w.x b
      u * ((w.H a a - w.H b b)/r) +
      v * ((w.G a a - w.G b b)/r - 2*((w.G a a - w.G b b)/r)) +
      z * ((2*w.H a a*w.G a a-2*w.H b b*w.G b b)/r -
        2*(w.H a a+w.H b b)*((w.G a a-w.G b b)/r)) := by
  rw [raw,trace_at,direct_perturb h u v z hab.symm,rho_matched h _ hab]
  have e : (perturb w u v z).eval (realS w) = w.field 0 0 u v z := w.field_eval _ _ _ _ _
  rw [e]
  simp only [mul_smul_comm,smul_mul_assoc,← smul_add, Weights.field,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,w.HG_diag,w.GH_diag]
  rw [← Matrix.add_apply (w.H * bracket (unitAt b a) w.G),mixed_entry]
  simp only [bracket,unitAt,Matrix.sub_apply,single_mul_apply_same,mul_single_apply_same,
    ← neg_sub (w.x a) (w.x b), inv_neg, div_eq_mul_inv]
  ring

theorem formula_9_12 (h : Rules w T) (had : Rigid.Admissible w)
    (hb : w.b ≠ 0) (u v z : ℝ) {a b : Site n} (hab : a ≠ b) :
    raw w T (perturb w u v z) (unitAt a b) (unitAt b a) =
      let p := fun i => 1/w.x i
      let q := fun i => 1/(w.b - w.x i)
      u * (-w.h * p a * p b) + v * (-w.g * q a * q b) +
        z * (-(2*w.h*w.g/w.b) * (p a+q a) * (p b+q b)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := matched_variations w.b w.h w.g (w.x a) (w.x b)
    hb (w.x_ne_zero a) (w.x_ne_zero b) (w.bx_ne_zero had a) (w.bx_ne_zero had b)
    (w.x_injective.ne hab)
  simp only [pair_perturb h _ _ _ hab, w.H_diag,w.G_diag had, h₁,h₂,h₃,h₄]
