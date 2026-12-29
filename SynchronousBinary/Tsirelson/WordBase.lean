import SynchronousBinary.Tsirelson.WordRotation
import SynchronousBinary.Tsirelson.RigidChainM

/-! The unperturbed physical response at the diagonal field. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Rotation
open Matrix Rigid Response Physical Shift
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {w : Weights n} {T : Gen n}

lemma base_field (w : Weights n) :
    (base w).eval (realS w) = diagonal (fun i => w.x i ^ 2 - 100*w.x i) := by
  rw [show (base w).eval (realS w) = w.field 1 (-100) 0 0 0 from w.field_eval _ _ _ _ _]
  simp only [Weights.field, w.A_eq, pow_two, diagonal_mul_diagonal,zero_smul,
    add_zero, one_smul]
  ext i j
  by_cases e : i = j
  · subst j
    simp [sub_eq_add_neg]
  · simp [e]

lemma base_direct (h : Rules w T) (Y : Rigid.Mat n) (hy : trace Y = 0) :
    (base w).derivative (realS w) (Z w T Y) =
      Band.chainP Y * w.A + w.A * Band.chainP Y - (100:ℝ) • Band.chainP Y := by
  have hd : (base w).sumPair (Z w T Y) = Band.chainP Y := h.left Y hy
  have he : (base w).sumPair (realS w) = w.A := rfl
  simp only [Parameters.derivative,hd,he]
  simp [base,sub_eq_add_neg]

lemma unit_direct (h : Rules w T) {a b : Site n} (hab : a ≠ b) :
    (base w).derivative (realS w) (Z w T (unitAt a b)) = 0 := by
  simp [Parameters.derivative,base,Parameters.sumPair,Z,h.unit _ hab,bracket]

lemma unit_right (h : Rules w T) {a b : Site n} (hab : a ≠ b) (X : Rigid.Mat n) :
    raw w T (base w) X (unitAt a b) = (w.x a + w.x b - 100) * X b a := by
  rw [raw,unit_direct h hab, mul_zero,trace_zero,mul_zero,zero_add,
    base_field,rho_diagonal_right h _ hab,divided_difference _ _ _ (w.x_injective.ne hab)]
  ring

lemma unit_left_zero (h : Rules w T) {a b : Site n} (hab : a ≠ b)
    (X : Rigid.Mat n) (hx : trace X = 0) :
    raw w T (base w) (unitAt a b) X = (w.x a + w.x b - 100) * X b a := by
  rw [raw,base_direct h X hx, trace_at,base_field,rho_diagonal h _ hab X hx,
    divided_difference _ _ _ (w.x_injective.ne hab),w.A_eq,Matrix.sub_apply,
    Matrix.add_apply,mul_diagonal,diagonal_mul,Matrix.smul_apply,Band.chainP,
    diagonal_apply_ne _ hab.symm]
  simp only [smul_eq_mul]
  ring

lemma unit_left (h : Rules w T) {a b : Site n} (hab : a ≠ b) (X : Rigid.Mat n) :
    raw w T (base w) (unitAt a b) X = (w.x a + w.x b - 100) * X b a := by
  let t := X.trace / (Fintype.card (Site n) : ℝ)
  have ht : trace (X - t • (1 : Rigid.Mat n)) = 0 := by
    rw [trace_sub,trace_smul,trace_one,smul_eq_mul,sub_eq_zero]
    exact (div_mul_cancel₀ X.trace (by positivity)).symm
  have he : Z w T (X - t • 1) = Z w T X := by
    funext i
    simp only [Z,map_sub,map_smul,h.zero,smul_zero,sub_zero]
  simpa only [raw,rho,he,Matrix.sub_apply,Matrix.smul_apply,
    one_apply_ne hab.symm,smul_zero,sub_zero] using unit_left_zero h hab _ ht

lemma raw_diagonal (h : Rules w T) (a : Site n) :
    let X := unitAt a a - unitAt (0 : Site n) 0
    let P := Band.chainP X
    raw w T (base w) X X =
      2 * trace (X * (P * w.A + w.A * P - (100:ℝ) • P)) := by
  let X := unitAt a a - unitAt (0 : Site n) 0
  have hx : trace X = 0 := by simp [X,unitAt]
  have hc : bracket ((base w).eval (realS w)) X = 0 := by
    rw [base_field]
    unfold X
    rw [show ∀ A B C : Rigid.Mat n, bracket A (B-C) = bracket A B - bracket A C by
      intros; simp only [bracket,sub_mul,mul_sub]; abel, diagonal_unit,diagonal_unit]
    simp
  change raw w T (base w) X X = _
  rw [raw,base_direct h X hx,rho]
  simp only [hc,map_zero,zero_mul,trace_zero,mul_zero,Finset.sum_const_zero,add_zero]
  rfl

end SynchronousBinary.Tsirelson.Word.Rotation
