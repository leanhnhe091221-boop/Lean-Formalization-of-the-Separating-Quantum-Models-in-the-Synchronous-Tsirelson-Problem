import SynchronousBinary.Tsirelson.ResponseMoment
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! Bounded families of frames with common physical weights admit a
single frame over the ℓ∞ product. This lets us make the section estimates
uniform over all auxiliary algebras in the family. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow
open scoped ENNReal
set_option maxHeartbeats 1000000

variable {ι : Type*} {A : ι → Type*}
  [∀ j, NormedRing (A j)] [∀ j, NormedAlgebra ℝ (A j)] [∀ j, StarRing (A j)]

/-- The weights and the scalar sum are fixed. The physical operators and
all three linear maps have a common bound on every amplification. -/
structure Family (A : ι → Type*) [∀ j, NormedRing (A j)]
    [∀ j, NormedAlgebra ℝ (A j)] [∀ j, StarRing (A j)] where
  F : ∀ j, Frame (A j)
  w : Fin 4 → ℝ
  b : ℝ
  hw : ∀ j, (F j).w = w
  hb : ∀ j, (F j).b = b
  K : ℝ
  hK : 0 ≤ K
  hs : ∀ j i, ‖(F j).s i‖ ≤ K
  hE : ∀ j, ‖(F j).E‖ ≤ K
  hT : ∀ j i, ‖(F j).T i‖ ≤ K
  hU : ∀ j i, ‖(F j).U i‖ ≤ K

namespace Family
variable (D : Family A)

omit [∀ j, NormedAlgebra ℝ (A j)] [∀ j, StarRing (A j)] in
private theorem bounded {f : ∀ j, A j} {K : ℝ} (h : ∀ j, ‖f j‖ ≤ K) : Memℓp f ∞ :=
  memℓp_infty ⟨K, by rintro _ ⟨i,rfl⟩; exact h i⟩

private def liftMap (L : ∀ j, A j →L[ℝ] A j) (h : ∀ j, ‖L j‖ ≤ D.K) :
    lp A ∞ →L[ℝ] lp A ∞ :=
  let b (x : lp A ∞) (j : ι) : ‖L j (x j)‖ ≤ D.K * ‖x‖ :=
    ((L j).le_of_opNorm_le (h j) (x j)).trans
      (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x j) D.hK)
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun j => L j (x j), bounded (b x)⟩
      map_add' := fun x y => lp.ext (funext fun j => map_add (L j) (x j) (y j))
      map_smul' := fun c x => lp.ext (funext fun j => map_smul (L j) c (x j)) }
    D.K (fun x => lp.norm_le_of_forall_le (mul_nonneg D.hK (norm_nonneg _)) (b x))

omit [∀ j, NormedAlgebra ℝ (A j)] [∀ j, StarRing (A j)] in
theorem sum_apply (x : Fin 4 → lp A ∞) (j : ι) : (∑ i, x i) j = ∑ i, x i j := by
  rw [lp.coeFn_sum, Finset.sum_apply]

variable [∀ j, NormOneClass (A j)] [∀ j, NormedStarGroup (A j)]

/-- The bounded product of the family. -/
def product : Frame (lp A ∞) where
  w := D.w
  b := D.b
  s i := ⟨fun j => (D.F j).s i, bounded (fun j => D.hs j i)⟩
  E := D.liftMap (fun j => (D.F j).E) D.hE
  T i := D.liftMap (fun j => (D.F j).T i) (fun j => D.hT j i)
  U i := D.liftMap (fun j => (D.F j).U i) (fun j => D.hU j i)
  star_s i := lp.ext (funext fun j => (D.F j).star_s i)
  sq_s i := lp.ext (funext fun j => (D.F j).sq_s i)
  base := by
    apply lp.ext
    funext j
    rw [sum_apply, ← D.hw j, ← D.hb j]
    exact (D.F j).base
  idem x := lp.ext (funext fun j => (D.F j).idem (x j))
  star_E x := lp.ext (funext fun j => (D.F j).star_E (x j))
  E_s i x := lp.ext (funext fun j => (D.F j).E_s i (x j))
  E_br x y := lp.ext (funext fun j => (D.F j).E_br (x j) (y j))
  adj i x y := lp.ext (funext fun j => (D.F j).adj i (x j) (y j))
  E_U i x := lp.ext (funext fun j => (D.F j).E_U i (x j))
  star_T i x := lp.ext (funext fun j => (D.F j).star_T i (x j))
  star_U i x := lp.ext (funext fun j => (D.F j).star_U i (x j))
  lift x := by
    apply lp.ext
    funext j
    rw [sum_apply, ← D.hw j]
    exact (D.F j).lift (x j)
  dual x := by
    apply lp.ext
    funext j
    rw [sum_apply, ← D.hw j]
    exact (D.F j).dual (x j)

@[simp] theorem product_w : D.product.w = D.w := rfl
@[simp] theorem product_b : D.product.b = D.b := rfl
@[simp] theorem product_s (i : Fin 4) (j : ι) : D.product.s i j = (D.F j).s i := rfl
@[simp] theorem product_T (i : Fin 4) (x : lp A ∞) (j : ι) :
    D.product.T i x j = (D.F j).T i (x j) := rfl
@[simp] theorem product_U (i : Fin 4) (x : lp A ∞) (j : ι) :
    D.product.U i x j = (D.F j).U i (x j) := rfl
@[simp] theorem product_E (x : lp A ∞) (j : ι) :
    D.product.E x j = (D.F j).E (x j) := rfl

theorem product_C_zero (x : lp A ∞) (j : ι) :
    D.product.C 0 x j = (D.F j).C 0 (x j) := by
  simp only [Frame.C, Frame.adjoint, map_zero, neg_zero, rotate_zero,
    twirl_zero, Frame.R_zero, sum_apply, product_w, ← D.hw j]
  rfl

end Family
end SynchronousBinary.Tsirelson.Response.Flow
