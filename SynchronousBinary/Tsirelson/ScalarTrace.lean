import SynchronousBinary.POVMProjectionBlocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! ## Scalar partial trace, §8
The two corners are projections in a common tracial star algebra. The trace is
real linear, as is the real part of any complex linear trace. Indexing the
nonzero costs by a separate type keeps the label of cost zero out of words. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
open Matrix
open scoped BigOperators
variable {A I : Type*} [Ring A] [StarRing A] [Algebra ℝ A]

def X (V : I → A) (i : I) : A := V i * star (V i)
def Y (V : I → A) (i : I) : A := star (V i) * V i
def blocks (V : I → A) : Matrix I I A := fun i j => V i * star (V j)

/-- Both moment identities (8.2), with the trace of the initial corner
unnormalized. -/
theorem trace_moments (τ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (V : I → A) (i j : I) :
    τ (X V i) = τ (Y V i) ∧ τ (X V i ^ 2) = τ (Y V i ^ 2) ∧
    τ (Y V i * Y V j) = τ (blocks V i j * blocks V j i) := by
  unfold X Y blocks
  refine ⟨cyc _ _, ?_, ?_⟩
  · simp only [sq, mul_assoc]
    rw [cyc (V i) _, mul_assoc, mul_assoc]
  · simp only [mul_assoc]
    rw [cyc (star (V i)) _, mul_assoc, mul_assoc]

/-- The converse column construction, including the two-corner support
condition. -/
theorem projection_of_column [Fintype I] (V : I → A) (B C : A) (κ : ℝ)
    (init : ∀ i, V i * B = V i)
    (sX : ∑ i, X V i = κ • C) (sY : ∑ i, Y V i = B) :
    IsStarProjection (blocks V) ∧ (∑ i, blocks V i i) = κ • C := by
  refine ⟨⟨?_, ?_⟩, sX⟩
  · change blocks V * blocks V = blocks V
    ext i j
    rw [Matrix.mul_apply]
    change (∑ k, V i * star (V k) * (V k * star (V j))) = V i * star (V j)
    calc
      _ = ∑ k, V i * Y V k * star (V j) := by simp only [Y, mul_assoc]
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, sY, init]
  · change (blocks V)ᴴ = blocks V
    ext i j
    simp [blocks]

omit [Algebra ℝ A] in
/-- Diagonal compressions in the initial corner when the initial projection
is taken to be the given block projection itself. -/
theorem corner_moments [Fintype I] [DecidableEq I]
    (τ : A →+ ℂ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (P : Matrix I I A) (hP : IsStarProjection P) :
    (∑ i, P * single i i 1 * P) = P ∧
      ∀ i j : I, (∑ k, τ (((P * single i i 1 * P) * (P * single j j 1 * P) : Matrix I I A) k k)) =
        τ (P i j * P j i) := by
  constructor
  · rw [← Matrix.sum_mul, ← Matrix.mul_sum, coordinate_projection_sum,
      Matrix.mul_one, hP.isIdempotentElem.eq]
  · exact fun i j => (amplified_corner_pairing τ cyc P (single i i 1) (single j j 1)
      hP.isIdempotentElem.eq).trans (coordinate_trace_pairing τ P i j)

def swap (κ : ℝ) (V : I → A) (i : I) : A := (Real.sqrt κ)⁻¹ • star (V i)

section Dual
variable [StarModule ℝ A]

theorem swap_families {κ : ℝ} (hκ : 0 < κ) (V : I → A) (i : I) :
    X (swap κ V) i = κ⁻¹ • Y V i ∧ Y (swap κ V) i = κ⁻¹ • X V i := by
  have h : (Real.sqrt κ)⁻¹ * (Real.sqrt κ)⁻¹ = κ⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hκ.le]
  simp only [swap, X, Y, star_smul, star_star, star_trivial, smul_mul_assoc,
    mul_smul_comm, smul_smul, h, and_self]

theorem swap_sums [Fintype I] {κ : ℝ} (hκ : 0 < κ)
    (V : I → A) (B C : A)
    (sX : ∑ i, X V i = κ • C) (sY : ∑ i, Y V i = B) :
    (∑ i, X (swap κ V) i) = κ⁻¹ • B ∧ (∑ i, Y (swap κ V) i) = C := by
  simp only [fun i => (swap_families hκ V i).1, fun i => (swap_families hκ V i).2,
    ← Finset.smul_sum, sX, sY, inv_smul_smul₀ hκ.ne', and_self]

theorem swap_involutive {κ : ℝ} (hκ : 0 < κ) (V : I → A) :
    swap κ⁻¹ (swap κ V) = V := by
  funext i
  simp [swap, Real.sqrt_inv, smul_smul, (Real.sqrt_pos.mpr hκ).ne']

theorem swap_scores {κ : ℝ} (hκ : 0 < κ) (τ : A →ₗ[ℝ] ℝ)
    (cyc : ∀ a b, τ (a*b) = τ (b*a)) (V : I → A) (i j : I) :
    τ (X (swap κ V) i * X (swap κ V) j) / κ = τ (Y V i * Y V j) / κ ^ 3 ∧
    τ (Y (swap κ V) i * Y (swap κ V) j) / κ = τ (X V i * X V j) / κ ^ 3 ∧
    τ (X (swap κ V) i) / κ = τ (X V i) / κ ^ 2 := by
  simp only [fun k => (swap_families hκ V k).1, fun k => (swap_families hκ V k).2,
    smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, (trace_moments τ cyc V i j).1]
  refine ⟨?_, ?_, ?_⟩ <;> ring
end Dual

/-- Equation (8.3). Only normality of the zero label is needed. -/
theorem flow [Fintype I] (W : I → A) (o E : A) (r : ℝ)
    (ho : o * star o = star o * o)
    (sX : o * star o + (∑ i, X W i) = (1-r) • (1 : A))
    (sY : star o * o + (∑ i, Y W i) = 1-E) :
    (∑ i, (X W i - Y W i)) = E - r • (1 : A) := by
  rw [ho, sub_smul, one_smul] at sX
  rw [Finset.sum_sub_distrib, ← add_sub_add_left_eq_sub _ _ (star o * o), sX, sY]
  abel

end SynchronousBinary.Tsirelson.ScalarTrace
