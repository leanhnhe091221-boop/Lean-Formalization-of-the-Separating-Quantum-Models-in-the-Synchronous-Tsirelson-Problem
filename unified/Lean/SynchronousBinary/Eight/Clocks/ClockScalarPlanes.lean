import SynchronousBinary.Eight.Clocks.ClockScalarDefinitions
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockScalar
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem plane_mul (π : I ≃ I) (a b c d a' b' c' d' : I → ℂ) :
    plane π a b c d * plane π a' b' c' d' =
      plane π (fun i => a i*a' i+b i*c' i) (fun i => a i*b' i+b i*d' i)
        (fun i => c i*a' i+d i*c' i) (fun i => c i*b' i+d i*d' i) := by
  ext i j
  cases i <;> cases j <;>
    simp [plane,Matrix.mul_apply,Fintype.sum_sum_type,ite_mul,mul_ite] <;>
    (try simp [← π.eq_symm_apply,← π.symm_apply_eq,ite_mul,mul_ite]) <;> split_ifs <;> simp_all

theorem plane_star (π : I ≃ I) (a b c d : I → ℂ) :
    star (plane π a b c d)=plane π (fun i => star (a i)) (fun i => star (c i))
      (fun i => star (b i)) (fun i => star (d i)) := by
  ext i j
  cases i <;> cases j <;> simp [plane,star_apply,conjTranspose_apply] <;>
    split_ifs <;> simp_all

theorem plane_trace (π : I ≃ I) (a b c d : I → ℂ) :
    Matrix.trace (plane π a b c d)=∑ i, (a i+d i) := by
  simp only [Matrix.trace,Matrix.diag,plane,ite_true,Fintype.sum_sum_type,Finset.sum_add_distrib]
  rw [π.symm.sum_comp]

theorem coefficients (x : ℝ) (hx : 0≤x) (hx1 : x≤1) :
    c x^2=(1+(x:ℂ))/2 ∧ s x^2=(1-(x:ℂ))/2 := by
  constructor <;> simp only [c,s] <;> norm_cast <;> apply Real.sq_sqrt <;> linarith

theorem p_projection (x : I → ℝ) (π : I ≃ I) (hx : ∀ i, 0≤x i)
    (hx1 : ∀ i, x i≤1) : IsStarProjection (p x π) := by
  constructor
  · change p x π*p x π=p x π
    rw [p,plane_mul]
    congr 1 <;> funext i <;>
      have h : c (x i)^2+s (x i)^2=1 := by
        rw [(coefficients (x i) (hx i) (hx1 i)).1,(coefficients (x i) (hx i) (hx1 i)).2]; ring
    all_goals first | linear_combination c (x i)^2*h | linear_combination c (x i)*s (x i)*h | linear_combination s (x i)^2*h
  · change star (p x π)=p x π
    simp [p,plane_star,c,s]

theorem q_projection (x : I → ℝ) (π : I ≃ I) (hx : ∀ i, 0≤x i)
    (hx1 : ∀ i, x i≤1) : IsStarProjection (q x π) := by
  constructor
  · change q x π*q x π=q x π
    rw [q,plane_mul]
    congr 1 <;> funext i <;>
      have h : c (x i)^2+s (x i)^2=1 := by
        rw [(coefficients (x i) (hx i) (hx1 i)).1,(coefficients (x i) (hx i) (hx1 i)).2]; ring
    all_goals first | linear_combination c (x i)^2*h | linear_combination c (x i)*s (x i)*h | linear_combination s (x i)^2*h
  · change star (q x π)=q x π
    simp [q,plane_star,c,s]

theorem plane_add (π : I ≃ I) (a b c d a' b' c' d' : I → ℂ) :
    plane π a b c d+plane π a' b' c' d'=
      plane π (a+a') (b+b') (c+c') (d+d') := by
  ext i j
  cases i <;> cases j <;> simp [plane] <;> split_ifs <;> simp

@[simp] theorem star_c (x : ℝ) : star (c x)=c x := by simp [c]
@[simp] theorem star_s (x : ℝ) : star (s x)=s x := by simp [s]

@[simp] theorem conj_c (x : ℝ) : (starRingEnd ℂ) (c x)=c x := star_c x
@[simp] theorem conj_s (x : ℝ) : (starRingEnd ℂ) (s x)=s x := star_s x

theorem J_diagonal (x : I → ℝ) (π : I ≃ I) (t : I → ℂ) :
    J x π * Matrix.diagonal t * (J x π).conjTranspose=
      plane π (fun i => t (π i)*s (x i)^2) (fun i => t (π i)*c (x i)*s (x i))
        (fun i => t (π i)*c (x i)*s (x i)) (fun i => t (π i)*c (x i)^2) := by
  ext i j
  cases i <;> cases j <;>
    simp [J,plane,Matrix.mul_apply,Matrix.diagonal,Matrix.conjTranspose_apply,
      ite_mul,mul_ite] <;>
    split_ifs <;> simp_all <;> ring <;> simp

theorem J_isometry (x : I → ℝ) (π : I ≃ I) (hx : ∀ i, 0≤x i)
    (hx1 : ∀ i, x i≤1) : (J x π).conjTranspose*J x π=1 := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [J,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.conjTranspose_apply,
      ite_mul,mul_ite,← π.eq_symm_apply,Matrix.one_apply]
    have hc := coefficients (x (π.symm i)) (hx (π.symm i)) (hx1 (π.symm i))
    rw [←pow_two,←pow_two,hc.1,hc.2]
    ring
  · simp [J,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.conjTranspose_apply,
      ite_mul,mul_ite,← π.eq_symm_apply,Matrix.one_apply,h,Ne.symm h]

end SynchronousBinary.ClockScalar
