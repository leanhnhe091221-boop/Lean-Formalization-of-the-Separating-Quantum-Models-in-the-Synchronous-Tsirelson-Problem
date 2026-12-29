import SynchronousBinary.Tsirelson.WordRotation

/-! Bilinearity and the exact affine dependence on the three field
perturbations in §9.2. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Rotation
open Matrix Rigid Response Physical Shift
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (w : Rigid.Weights n) (T : Gen n) (a : Shift.Parameters)

private lemma br_add_left (K L X : Rigid.Mat n) :
    bracket (K+L) X = bracket K X + bracket L X := by
  simp only [bracket,add_mul,mul_add]
  abel

private lemma br_add_right (K X Y : Rigid.Mat n) :
    bracket K (X+Y) = bracket K X + bracket K Y := by
  simp only [bracket,add_mul,mul_add]
  abel

private lemma br_scale_left (s : ℝ) (K X : Rigid.Mat n) :
    bracket (s • K) X = s • bracket K X := by
  rw [bracket,bracket,smul_mul_assoc,mul_smul_comm,smul_sub]

private lemma br_scale_right (s : ℝ) (K X : Rigid.Mat n) :
    bracket K (s • X) = s • bracket K X := by
  rw [bracket,bracket,mul_smul_comm,smul_mul_assoc,smul_sub]

private lemma Z_add (X Y : Rigid.Mat n) (i : Fin 4) :
    Z w T (X+Y) i = Z w T X i + Z w T Y i := by
  simp only [Z,map_add,br_add_left]

private lemma Z_scale (s : ℝ) (Y : Rigid.Mat n) (i : Fin 4) :
    Z w T (s • Y) i = s • Z w T Y i := by
  simp only [Z,map_smul,br_scale_left]


private lemma deriv_add (X Y : Rigid.Mat n) :
    a.derivative (realS w) (Z w T (X+Y)) =
      a.derivative (realS w) (Z w T X) + a.derivative (realS w) (Z w T Y) := by
  have p : a.sumPair (Z w T (X+Y)) = a.sumPair (Z w T X) + a.sumPair (Z w T Y) := by
    simp only [Parameters.sumPair,Z_add,smul_add]; abel
  have d (i j : Fin 4) : a.diffPair (Z w T (X+Y)) i j =
      a.diffPair (Z w T X) i j + a.diffPair (Z w T Y) i j := by
    simp only [Parameters.diffPair,Z_add,smul_add]; abel
  simp only [Parameters.derivative,p,d,add_mul,mul_add,smul_add]
  abel

private lemma deriv_scale (s : ℝ) (Y : Rigid.Mat n) :
    a.derivative (realS w) (Z w T (s • Y)) = s • a.derivative (realS w) (Z w T Y) := by
  have p : a.sumPair (Z w T (s • Y)) = s • a.sumPair (Z w T Y) := by
    simp only [Parameters.sumPair,Z_scale]
    module
  have d (i j : Fin 4) :
      a.diffPair (Z w T (s • Y)) i j = s • a.diffPair (Z w T Y) i j := by
    simp only [Parameters.diffPair,Z_scale]
    module
  simp only [Parameters.derivative,p,d,smul_mul_assoc,mul_smul_comm]
  module


lemma raw_add_left (X Y Z' : Rigid.Mat n) :
    raw w T a (X+Y) Z' = raw w T a X Z' + raw w T a Y Z' := by
  simp only [raw,rho,br_add_right,map_add,add_mul,trace_add,mul_add,Finset.sum_add_distrib]
  ring

lemma raw_add_right (X Y Z' : Rigid.Mat n) :
    raw w T a X (Y+Z') = raw w T a X Y + raw w T a X Z' := by
  simp only [raw,rho,deriv_add,Z_add,mul_add,trace_add,Finset.sum_add_distrib]
  ring

lemma raw_smul_left (s : ℝ) (X Y : Rigid.Mat n) :
    raw w T a (s • X) Y = s • raw w T a X Y := by
  simp only [raw,rho,br_scale_right,map_smul,smul_mul_assoc,trace_smul,smul_eq_mul,
    mul_add,Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

lemma raw_smul_right (s : ℝ) (X Y : Rigid.Mat n) :
    raw w T a X (s • Y) = s • raw w T a X Y := by
  simp only [raw,rho,deriv_scale,Z_scale,mul_smul_comm,trace_smul,smul_eq_mul,
    mul_add,Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- The physical bilinear form before polarization. -/
def B : Rigid.Mat n →ₗ[ℝ] Rigid.Mat n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (raw w T a) (raw_add_left w T a) (raw_smul_left w T a)
    (raw_add_right w T a) (raw_smul_right w T a)

lemma B_apply (X Y : Rigid.Mat n) : B w T a X Y = raw w T a X Y := rfl


lemma eval_perturb (t u v z : ℝ) :
    (w.parameters 1 (-100) (t*u) (t*v) (t*z)).eval (realS w) =
      (base w).eval (realS w) + t • (perturb w u v z).eval (realS w) := by
  simp only [Rigid.Weights.parameters,base,perturb,Parameters.eval,Parameters.sumPair,
    Parameters.diffPair,zero_mul,zero_smul,zero_add,add_zero,smul_add,smul_smul]
  abel

lemma derivative_perturb (t u v z : ℝ) (Y : Fin 4 → Rigid.Mat n) :
    (w.parameters 1 (-100) (t*u) (t*v) (t*z)).derivative (realS w) Y =
      (base w).derivative (realS w) Y + t • (perturb w u v z).derivative (realS w) Y := by
  simp only [Rigid.Weights.parameters,base,perturb,Parameters.derivative,Parameters.sumPair,
    Parameters.diffPair,zero_mul,zero_smul,zero_add,add_zero,smul_add,smul_smul]
  abel

lemma rho_perturb (t : ℝ) (K L X Y : Rigid.Mat n) :
    rho w T (K + t • L) X Y = rho w T K X Y + t * rho w T L X Y := by
  simp only [rho,br_add_left,br_scale_left,map_add,map_smul,add_mul,smul_mul_assoc,
    trace_add,trace_smul,smul_eq_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring


/-- No remainder occurs along these three directions in field space. -/
theorem B_perturb (t u v z : ℝ) :
    B w T (w.parameters 1 (-100) (t*u) (t*v) (t*z)) =
      B w T (base w) + t • B w T (perturb w u v z) := by
  apply LinearMap.ext
  intro X
  apply LinearMap.ext
  intro Y
  change raw w T _ X Y = raw w T (base w) X Y + t * raw w T (perturb w u v z) X Y
  rw [raw,raw,raw,eval_perturb,derivative_perturb,rho_perturb,
    mul_add,mul_smul_comm,trace_add,trace_smul,smul_eq_mul]
  ring

end SynchronousBinary.Tsirelson.Word.Rotation
