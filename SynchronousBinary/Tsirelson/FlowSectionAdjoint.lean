import SynchronousBinary.Tsirelson.Physical

/-! A physical right inverse need not be the Laplacian right inverse.
For a prescribed choice, recover its bilinear trace adjoint before
amplification. This permits the explicit generators of §9.2. -/

noncomputable section
set_option maxHeartbeats 240000
namespace SynchronousBinary.Tsirelson.Physical
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nondegenerate bilinear trace duality, in matrix coordinates. -/
def traceAdjoint (T : Mat ι →ₗ[ℂ] Mat ι) : Mat ι →ₗ[ℂ] Mat ι where
  toFun Y := Matrix.of fun a b => (T (Matrix.single b a 1) * Y).trace
  map_add' X Y := by ext; simp [mul_add]
  map_smul' c X := by ext; simp

theorem traceAdjoint_apply (T : Mat ι →ₗ[ℂ] Mat ι) (Y : Mat ι) (a b : ι) :
    traceAdjoint T Y a b = (T (Matrix.single b a 1) * Y).trace := rfl

theorem traceAdjoint_pair (T : Mat ι →ₗ[ℂ] Mat ι) (X Y : Mat ι) :
    (T X * Y).trace = (X * traceAdjoint T Y).trace := by
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_single_mul,traceAdjoint_apply]
  have he : Matrix.single i j (X i j) = X i j • Matrix.single i j (1:ℂ) := by
    ext k l
    simp [Matrix.single_apply]
  rw [he,map_smul,smul_mul_assoc,trace_smul]

theorem traceAdjoint_star (T : Mat ι →ₗ[ℂ] Mat ι)
    (h : ∀ X, T (star X) = -star (T X)) (Y : Mat ι) :
    traceAdjoint T (star Y) = -star (traceAdjoint T Y) := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro X
  have e := congrArg star (traceAdjoint_pair T (star X) Y)
  have ht (A : Mat ι) : star A.trace = (star A).trace := by
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  rw [ht,ht,h,star_mul,star_neg,star_star,star_mul,star_star,mul_neg,trace_neg,
    trace_mul_comm,trace_mul_comm (star (traceAdjoint T Y))] at e
  rw [←traceAdjoint_pair,mul_neg,trace_neg,← e,neg_neg]

/-- The physical generator identities before extension to the auxiliary algebra. -/
structure Generators (p : Block ι) where
  T : Fin 4 → Mat ι →ₗ[ℂ] Mat ι
  one : ∀ i, T i 1 = 0
  star_T : ∀ i X, T i (star X) = -star (T i X)
  lift : ∀ X, ∑ i, p.w i • D (p.s i) (T i X) = X - E X

namespace Generators
variable {p : Block ι} (g : Generators p)

def U (i : Fin 4) : Mat ι →ₗ[ℂ] Mat ι := traceAdjoint (g.T i)

theorem adj (i : Fin 4) (X Y : Mat ι) : (g.T i X * Y).trace = (X * g.U i Y).trace :=
  traceAdjoint_pair _ _ _

theorem star_U (i : Fin 4) (Y : Mat ι) : g.U i (star Y) = -star (g.U i Y) :=
  traceAdjoint_star _ (g.star_T i) Y

@[simp] theorem E_U (i : Fin 4) (X : Mat ι) : E (g.U i X) = 0 := by
  have h := g.adj i 1 X
  rw [g.one,zero_mul,trace_zero,one_mul] at h
  rw [E_apply,← h,zero_div,zero_smul]

theorem dual (X : Mat ι) : ∑ i, p.w i • g.U i (D (p.s i) X) = E X - X := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro Y
  have e := congrArg (fun Z => (Z * X).trace) (g.lift Y)
  simp only [Finset.sum_mul,Matrix.trace_sum,smul_mul_assoc,trace_smul,D_pair,g.adj,
    sub_mul,trace_sub,E_pair,smul_neg,Finset.sum_neg_distrib] at e
  simp only [Finset.mul_sum,Matrix.trace_sum,mul_smul_comm,trace_smul,mul_sub,trace_sub]
  exact (neg_eq_iff_eq_neg.mp e).trans (neg_sub _ _)

end Generators
end SynchronousBinary.Tsirelson.Physical
