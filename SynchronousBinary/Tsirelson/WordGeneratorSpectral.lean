import SynchronousBinary.Tsirelson.WordRotation

/-! The real spectral coordinates of (9.6), with the bilinear form
evaluated on the conjugated matrix units. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Rotation
open Matrix Rigid
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

def rot (U : Rigid.Mat n) (a b : Site n) : Rigid.Mat n := U * unitAt a b * Uᵀ

variable (B : Rigid.Mat n →ₗ[ℝ] Rigid.Mat n →ₗ[ℝ] ℝ) (U : Rigid.Mat n)

def H (a b : Site n) : ℝ :=
  (B (rot U a a) (rot U b b) + B (rot U b b) (rot U a a)) / 2

def N (a b : Site n) : ℝ :=
  (B (rot U a b) (rot U b a) + B (rot U b a) (rot U a b)) / 2

def M (o a b : Site n) : ℝ :=
  H B U a b - H B U a o - H B U o b + H B U o o -
    if a = b then 2 * N B U a o else 0

def R (o a b : Site n) : ℝ :=
  if a = b then 0 else N B U a b - N B U a o - N B U o b

lemma rot_apply (a b i j : Site n) : rot U a b i j = U i a * U j b := by
  rw [rot,unitAt,Matrix.mul_apply,Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · rw [mul_single_apply_same,mul_one,transpose_apply]
  · exact fun k _ hk => by rw [mul_single_apply_of_ne _ _ _ _ _ hk,zero_mul]

lemma H_symm (a b : Site n) : H B U a b = H B U b a := by rw [H,H,add_comm]
lemma N_symm (a b : Site n) : N B U a b = N B U b a := by rw [N,N,add_comm]

lemma M_symm (o a b : Site n) : M B U o a b = M B U o b a := by
  by_cases h : a = b
  · subst b
    rfl
  rw [M,M,if_neg h,if_neg (Ne.symm h),H_symm B U a b,H_symm B U o b,H_symm B U a o]
  ring

lemma R_symm (o a b : Site n) : R B U o a b = R B U o b a := by
  by_cases h : a = b
  · subst b
    rfl
  rw [R,R,if_neg h,if_neg (Ne.symm h),N_symm B U a b,N_symm B U o b,N_symm B U a o]
  ring

end SynchronousBinary.Tsirelson.Word.Rotation
