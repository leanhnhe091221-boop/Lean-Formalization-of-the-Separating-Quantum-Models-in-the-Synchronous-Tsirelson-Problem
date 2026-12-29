import Mathlib.Algebra.Order.Star.Real
import SynchronousBinary.Tsirelson.ResponseAnalytic
import SynchronousBinary.Tsirelson.BandHessian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The real, traceless symmetric transversal in the case-II physical block.
All derivatives use ordinary trace, with no factor 1/d. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Band Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def space (d : ℕ) : Submodule ℝ (Mat d) where
  carrier := {x | xᵀ = x ∧ trace x = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨h,h'⟩ ⟨k,k'⟩
    exact ⟨by rw [transpose_add,h,k],by rw [trace_add,h',k',add_zero]⟩
  smul_mem' := by
    rintro r x ⟨h,h'⟩
    exact ⟨by rw [transpose_smul,h],by rw [trace_smul,h',smul_zero]⟩

abbrev V (d : ℕ) := ↥(space d)

variable {d : ℕ}

theorem symm (x : V d) : x.valᵀ = x.val := x.property.1
theorem traceless (x : V d) : trace x.val = 0 := x.property.2

private theorem nondegenerate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (h : ∀ x, x ≠ 0 → 0 < b x x) :
    ∃ e : E ≃L[ℝ] (E →L[ℝ] ℝ), ∀ x y, e x y = b x y := by
  let c : E →ₗ[ℝ] (E →L[ℝ] ℝ) :=
    (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap.comp b
  obtain ⟨e,he⟩ := positive_hessian_iso c.toContinuousLinearMap h
  exact ⟨e,fun x y => by rw [he]; rfl⟩

def pair (d : ℕ) : V d →ₗ[ℝ] V d →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y : V d => trace (x.val * y.val))
    (by intros; simp [add_mul]) (by intros; simp [smul_mul_assoc])
    (by intros; simp [mul_add]) (by intros; simp [mul_smul_comm])

theorem pair_positive (x : V d) (hx : x ≠ 0) : 0 < pair d x x := by
  have hs : x.valᴴ = x.val := by rw [conjTranspose_eq_transpose_of_trivial,symm]
  have hp := (posSemidef_conjTranspose_mul_self x.val).trace_nonneg
  have he : trace (x.valᴴ*x.val) ≠ 0 := by
    rw [Ne,trace_conjTranspose_mul_self_eq_zero_iff]
    exact fun h => hx (Subtype.ext h)
  rw [hs] at hp he
  exact hp.lt_of_ne he.symm

def dual (d : ℕ) : V d ≃L[ℝ] (V d →L[ℝ] ℝ) :=
  (nondegenerate (pair d) pair_positive).choose

theorem dual_apply (x y : V d) : dual d x y = trace (x.val * y.val) := by
  rw [dual,(nondegenerate (pair d) pair_positive).choose_spec x y]
  rfl

def grad (f : V d → ℝ) (x : V d) : V d := (dual d).symm (fderiv ℝ f x)

def hess (f : V d → ℝ) (x : V d) : V d →L[ℝ] V d := fderiv ℝ (grad f) x

end SynchronousBinary.Tsirelson.Response.Phys
