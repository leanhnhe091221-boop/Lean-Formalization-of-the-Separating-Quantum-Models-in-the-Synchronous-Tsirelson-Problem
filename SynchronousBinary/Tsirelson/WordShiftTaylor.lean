import SynchronousBinary.Tsirelson.WordShiftScores
import SynchronousBinary.Tsirelson.WordShiftBlocks

/-! Formula (9.5) in the moving spectral coordinates. The remainder
estimate is independent of the coefficient algebra. The matrix K used
below is twice the first derivative, indexed by the two ordered entries
in its contraction with the projection. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Shift
open Filter ScalarTrace
open scoped Topology ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {I A : Type*} [Fintype I] [DecidableEq I]
variable [Ring A] [Algebra ℝ A]

def pairing (τ : A →ₗ[ℝ] ℝ) (P T : Matrix I I A) :=
  ∑ i, ∑ j, τ (P i j * T j i)

def base (e : A) (μ : ℝ) (c : I → ℝ) : Matrix (Option I) (Option I) A :=
  Matrix.diagonal (fun i => (μ + withRoot 0 c i) • e)

def response (K : ShiftKernel I) (P : Matrix I I A) : Matrix I I A :=
  fun i j => ∑ k, ∑ l, K j i k l • P k l

omit [DecidableEq I] in
theorem pairing_response (τ : A →ₗ[ℝ] ℝ) (K : ShiftKernel I) (P : Matrix I I A) :
    pairing τ P (response K P) = shiftQuadratic τ K P := by
  simp only [pairing, response, Finset.mul_sum, mul_smul_comm, map_sum, map_smul,
    smul_eq_mul, shiftQuadratic]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem pairing_base (τ : A →ₗ[ℝ] ℝ) {e : A} (hu : τ e = 1)
    (P : Matrix (Option I) (Option I) A) (hs : ∀ i, P i i * e = P i i)
    {κ : ℝ} (hκ : (∑ i, P i i) = κ • e) (μ : ℝ) (c : I → ℝ) :
    pairing τ P (base e μ c) = μ * κ + shiftLinear τ c P := by
  have h (i) : (∑ j, τ (P i j * base e μ c j i)) =
      μ * τ (P i i) + withRoot 0 c i * τ (P i i) := by
    rw [Finset.sum_eq_single i]
    · rw [base, Matrix.diagonal_apply_eq, mul_smul_comm, hs, map_smul, smul_eq_mul, add_mul]
    · intro j _ hj
      rw [base, Matrix.diagonal_apply_ne _ hj, mul_zero, map_zero]
    · simp
  simp only [pairing,h,Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum,
    hκ, map_smul, smul_eq_mul, hu, mul_one]
  congr 1
  rw [Fintype.sum_option]
  simp only [withRoot,Option.elim_none,zero_mul,zero_add,Option.elim_some,shiftLinear]

omit [DecidableEq I] in
theorem pairing_add (τ : A →ₗ[ℝ] ℝ) (P X Y : Matrix I I A) :
    pairing τ P (X+Y) = pairing τ P X + pairing τ P Y := by
  simp only [pairing,Matrix.add_apply,mul_add,map_add,Finset.sum_add_distrib]

omit [DecidableEq I] in
theorem pairing_smul (τ : A →ₗ[ℝ] ℝ) (P X : Matrix I I A) (t : ℝ) :
    pairing τ P (t • X) = t * pairing τ P X := by
  simp only [pairing,Matrix.smul_apply,mul_smul_comm,map_smul,smul_eq_mul,Finset.mul_sum]

def firstOrder (e : A) (μ t : ℝ) (c f : I → ℝ) (K : ShiftKernel (Option I))
    (P : Matrix (Option I) (Option I) A) :=
  base e μ c + (t/2) • (base e 0 f + response K P)

theorem pairing_firstOrder (τ : A →ₗ[ℝ] ℝ) {e : A} (hu : τ e = 1)
    (P : Matrix (Option I) (Option I) A) (hs : ∀ i, P i i * e = P i i)
    {κ : ℝ} (hκ : (∑ i, P i i) = κ • e)
    (μ t : ℝ) (c f : I → ℝ) (K : ShiftKernel (Option I)) :
    pairing τ P (firstOrder e μ t c f K P) =
      μ * κ + shiftLinear τ c P + (t/2) * shiftSecond τ K f P := by
  rw [firstOrder,pairing_add,pairing_smul,pairing_add,pairing_base τ hu P hs hκ,
    pairing_base τ hu P hs hκ,pairing_response,zero_mul,zero_add,shiftSecond]

section Bound
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

def errorMass (T : Matrix I I B) : ℝ := ∑ i, ∑ j, ‖T i j‖

theorem pairing_bound (τ : B →ₗ[ℝ] ℝ) {w : ℝ} (hw : 0 ≤ w) (ht : ∀ a, |τ a| ≤ w * ‖a‖)
    {P : Matrix I I B} (hp : IsStarProjection P) (T : Matrix I I B) :
    |pairing τ P T| ≤ w * errorMass T := by
  unfold pairing errorMass
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (ht _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) hw)
  exact mul_le_of_le_one_left (norm_nonneg _) (block_norm P hp i j)

theorem pairing_expansion (τ : B →ₗ[ℝ] ℝ) {w : ℝ} (hw : 0 ≤ w) (ht : ∀ a, |τ a| ≤ w * ‖a‖)
    {e : B} (hu : τ e = 1) {P : Matrix (Option I) (Option I) B}
    (hp : IsStarProjection P) (hs : ∀ i, P i i * e = P i i) {κ : ℝ}
    (hκ : (∑ i, P i i) = κ • e) (μ t : ℝ) (c f : I → ℝ) (K : ShiftKernel (Option I))
    (T : Matrix (Option I) (Option I) B) :
    |pairing τ P T - (μ * κ + shiftLinear τ c P + (t/2) * shiftSecond τ K f P)| ≤
      w * errorMass (T - firstOrder e μ t c f K P) := by
  rw [← pairing_firstOrder τ hu P hs hκ]
  have hsub (U : Matrix (Option I) (Option I) B) :
      pairing τ P T - pairing τ P U = pairing τ P (T-U) := by
    simp only [pairing, Matrix.sub_apply, mul_sub, map_sub, Finset.sum_sub_distrib]
  rw [hsub]
  exact pairing_bound τ hw ht hp _

end Bound
end SynchronousBinary.Tsirelson.Word.Shift
