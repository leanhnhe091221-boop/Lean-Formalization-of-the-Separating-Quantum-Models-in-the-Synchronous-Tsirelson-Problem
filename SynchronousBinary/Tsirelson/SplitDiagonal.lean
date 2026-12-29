import SynchronousBinary.Tsirelson.SplitAngular

/-! Extraction of diagonal pairings in each rotated Pauli frame. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Matrix MatrixAnalysis Filter
open Weighted (MQ utrace)

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

omit [StarRing A] [StarModule ℂ A] in
theorem half_cyclic (τ : A →ₗ[ℂ] ℂ) (ht : ∀ a b, τ (a*b) = τ (b*a)) (X Y : Half A) :
    halfTrace τ (X*Y) = halfTrace τ (Y*X) := by
  have hh := amplified_trace_cyclic τ.toAddMonoidHom ht X Y
  rw [Fin.sum_univ_two,Fin.sum_univ_two] at hh
  exact congrArg (· / 2) hh

theorem half_positive (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (X : Half (MQ d)) :
    0 ≤ gram (halfTrace (utrace d hd)) X := by
  change 0 ≤ ((utrace d hd ((Xᴴ*X) 0 0) + utrace d hd ((Xᴴ*X) 1 1))/2).re
  have h (a) : 0 ≤ (utrace d hd (star a*a)).re :=
    matrixUltratrace_gram_nonneg d hd (hyperfilter ℕ) a
  simp only [mul_apply,conjTranspose_apply, Fin.sum_univ_two,map_add,Complex.div_ofNat_re,
    Complex.add_re]
  exact div_nonneg (add_nonneg (add_nonneg (h _) (h _)) (add_nonneg (h _) (h _))) (by norm_num)

theorem half_real (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (X : Half (MQ d)) :
    (halfTrace (utrace d hd) (star X)).re = (halfTrace (utrace d hd) X).re := by
  have h (a) : utrace d hd (star a) = star (utrace d hd a) :=
    matrixUltratrace_star d hd (hyperfilter ℕ) a
  simp [halfTrace,star_eq_conjTranspose,h,Complex.div_ofNat_re]

def test (x y w : ℝ) (z : A) := rotateDiag x y z ((w:ℂ) • z)

theorem test_sa (x y w : ℝ) {z : A} (hz : IsSelfAdjoint z) :
    IsSelfAdjoint (test x y w z) := by
  change (test x y w z)ᴴ = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [test,rotateDiag,star_smul,hz.star_eq]

omit [StarRing A] [StarModule ℂ A] in
theorem test_comm {x y : ℝ} (hn : x^2+y^2=1) (s w : ℝ) (z : A) :
    carrier s x y * test x y w z = test x y w z * carrier s x y := by
  rw [carrier,test,rotateDiag_mul hn,rotateDiag_mul hn]
  simp only [zero_mul,mul_zero,zero_add,add_zero,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,smul_zero]
  rw [smul_comm (w:ℂ) (s:ℂ)]

omit [StarRing A] [StarModule ℂ A] in
theorem test_pair {x y : ℝ} (hn : x^2+y^2=1) (τ : A →ₗ[ℂ] ℂ) (w : ℝ)
    (b c f g z : A) :
    halfTrace τ (pauli b ((x:ℂ) • c - (y:ℂ) • f) ((y:ℂ) • c + (x:ℂ) • f) g *
      test x y w z) = τ ((b + (w:ℂ) • c) * z) := by
  have ht : test x y w z =
      pauli z ((x:ℂ) • ((w:ℂ) • z)) ((y:ℂ) • ((w:ℂ) • z)) 0 := by
    simp [test,rotateDiag,pauli]
  have h : (x:ℂ)^2 + (y:ℂ)^2 = 1 := by exact_mod_cast hn
  rw [ht,pauli_pair]
  simp only [add_mul,sub_mul,smul_mul_assoc,mul_smul_comm,map_add,map_sub,map_smul,smul_eq_mul,
    mul_zero,map_zero]
  linear_combination (w:ℂ) * τ (c*z) * h

omit [StarRing A] [StarModule ℂ A] in
theorem test_difference {x y : ℝ} (hn : x^2+y^2=1) (τ : A →ₗ[ℂ] ℂ) (w : ℝ)
    (b c f g p q z : A) :
    halfTrace τ ((pauli b ((x:ℂ) • c - (y:ℂ) • f) ((y:ℂ) • c + (x:ℂ) • f) g -
      rotated x y p q) * test x y w z) =
      τ ((b + (w:ℂ) • c - (mid p q + (w:ℂ) • dif p q)) * z) := by
  have h : rotated x y p q =
      pauli (mid p q) ((x:ℂ) • dif p q - (y:ℂ) • (0:A))
        ((y:ℂ) • dif p q + (x:ℂ) • (0:A)) 0 := by
    simp [rotated,rotateDiag,pauli]
  rw [h,sub_mul,map_sub,test_pair hn,test_pair hn,sub_mul,map_sub]

end SynchronousBinary.Tsirelson.Split
