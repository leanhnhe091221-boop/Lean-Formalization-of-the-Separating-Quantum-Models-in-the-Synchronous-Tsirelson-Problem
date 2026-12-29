import SynchronousBinary.Tsirelson.PermuteLinear
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An algebraic obstruction for ratios of homogeneous linear forms.
Permutation consistency forces the two forms to have the same sign
on the positive orthant. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute
set_option maxHeartbeats 1800000

private theorem quadratic_identity (a b c d u e f g h v s t r : ℝ)
    (hst : s ≠ t) (hsr : s ≠ r) (htr : t ≠ r)
    (hs : (a*s+b)*(c*s+d)*u = (e*s+f)*(g*s+h)*v)
    (ht : (a*t+b)*(c*t+d)*u = (e*t+f)*(g*t+h)*v)
    (hr : (a*r+b)*(c*r+d)*u = (e*r+f)*(g*r+h)*v)
    (x : ℝ) : (a*x+b)*(c*x+d)*u = (e*x+f)*(g*x+h)*v := by
  let A := a*c*u - e*g*v
  let B := (a*d+b*c)*u - (e*h+f*g)*v
  let C := b*d*u - f*h*v
  have H (y : ℝ) : (a*y+b)*(c*y+d)*u = (e*y+f)*(g*y+h)*v ↔
      A*y^2 + B*y + C = 0 := by
    rw [← sub_eq_zero]
    unfold A B C
    constructor <;> intro hz <;> linear_combination hz
  rw [H] at hs ht hr ⊢
  have hs' : A * (s+t) + B = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hst)
    linear_combination hs - ht
  have hr' : A * (s+r) + B = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hsr)
    linear_combination hs - hr
  have ha : A = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr htr)
    linear_combination hs' - hr'
  rw [ha,zero_mul,zero_add] at hs'
  simpa only [ha,hs',zero_mul,zero_add] using hs

private theorem compose_pair {a b c u v U V y z : ℝ}
    (hc : c ≠ 0) (h₁ : u*b = v*a) (h₂ : U*c = V*b) (h₃ : y*c = z*a) :
    u * U * z = v * V * y := by
  apply mul_right_cancel₀ hc
  linear_combination u*z*h₂ + V*z*h₁ - v*V*h₃

private theorem cycle_pair {a b c u v U V y z : ℝ}
    (hb : b ≠ 0) (h₁ : u*b = v*a) (h₂ : U*a = V*c) (h₃ : y*c = z*b) :
    u * U * y = v * V * z := by
  apply mul_right_cancel₀ hb
  linear_combination U*y*h₁ + v*y*h₂ + v*V*h₃

variable {x m : Fin 8 → ℝ} {A B C D E F : ℝ}

private theorem diagonal_agree (h : TripleEq x m A B C D E F)
    (hx : Function.Injective x) (hn : m 2 + m 7 ≠ 0)
    (i : Fin 8) (hi : i = 0 ∨ i = 1) :
    A*x i + B*x i + C*x 7 = D*x i + E*x i + F*x 7 := by
  let U := fun a b => A*a+B*b+C*x 7
  let V := fun a b => D*a+E*b+F*x 7
  have hij : i ≠ 2 := by rcases hi with rfl | rfl <;> decide
  have hir : i ≠ 7 := by rcases hi with rfl | rfl <;> decide
  obtain ⟨he,hu,hv⟩ := h i 2 7 hij hir (by decide)
  have h' (k : Fin 8) (hk : k = 3 ∨ k = 4 ∨ k = 5) :
      (B*x k+(A*x i+C*x 7))*(A*x k+(B*x 2+C*x 7))*V (x i) (x 2) =
      (E*x k+(D*x i+F*x 7))*(D*x k+(E*x 2+F*x 7))*U (x i) (x 2) := by
    have hik : i ≠ k := by rcases hi with rfl | rfl <;> rcases hk with rfl|rfl|rfl <;> decide
    have hk2 : k ≠ 2 := by rcases hk with rfl|rfl|rfl <;> decide
    have hk7 : k ≠ 7 := by rcases hk with rfl|rfl|rfl <;> decide
    unfold V U
    linear_combination compose_pair hn (h i k 7 hik hir hk7).1 (h k 2 7 hk2 hk7 (by decide)).1 he
  have hq := quadratic_identity _ _ _ _ _ _ _ _ _ _ _ _ _
    (hx.ne (show (3 : Fin 8) ≠ 4 by decide)) (hx.ne (show (3 : Fin 8) ≠ 5 by decide))
    (hx.ne (by decide)) (h' 3 (by simp)) (h' 4 (by simp)) (h' 5 (by simp)) (x i)
  apply mul_right_cancel₀ (mul_ne_zero hu hv)
  unfold U V at hq
  linear_combination hq

private theorem swap_identity (h : TripleEq x m A B C D E F)
    (hn : m 1 + m 7 ≠ 0) :
    (A*x 0+B*x 1+C*x 7)*(A*x 1+B*x 0+C*x 7) =
      (D*x 0+E*x 1+F*x 7)*(D*x 1+E*x 0+F*x 7) := by
  have he := (h 0 1 7 (by decide) (by decide) (by decide)).1
  have he' := (h 1 0 7 (by decide) (by decide) (by decide)).1
  apply mul_right_cancel₀ hn
  linear_combination (A*x 1+B*x 0+C*x 7)*he + (D*x 0+E*x 1+F*x 7)*he'

private theorem triangle_constraints (h : TripleEq x m A B C B A C)
    (hx : Function.Injective x) (hAB : A ≠ B)
    (hn : m 1 + m 7 ≠ 0) (hn' : m 2 + m 7 ≠ 0) :
    (A = 0 ∨ B = 0) ∧ (C = A ∨ C = B) := by
  have h₁ := compose_pair hn'
    (h 0 1 7 (by decide) (by decide) (by decide)).1
    (h 1 2 7 (by decide) (by decide) (by decide)).1
    (h 0 2 7 (by decide) (by decide) (by decide)).1
  have h₂a := (h 1 7 0 (by decide) (by decide) (by decide)).1
  have h₂b := (h 7 0 1 (by decide) (by decide) (by decide)).1
  rw [add_comm (m 7) (m 0)] at h₂a
  rw [add_comm (m 0) (m 1),add_comm (m 7) (m 1)] at h₂b
  have h₂ := cycle_pair hn (h 0 1 7 (by decide) (by decide) (by decide)).1 h₂a h₂b
  have ha := sub_ne_zero.mpr hAB
  have h01 := sub_ne_zero.mpr (hx.ne (show (0 : Fin 8) ≠ 1 by decide))
  have h12 := sub_ne_zero.mpr (hx.ne (show (1 : Fin 8) ≠ 2 by decide))
  have h02 := sub_ne_zero.mpr (hx.ne (show (0 : Fin 8) ≠ 2 by decide))
  have h17 := sub_ne_zero.mpr (hx.ne (show (1 : Fin 8) ≠ 7 by decide))
  have h70 := sub_ne_zero.mpr (hx.ne (show (7 : Fin 8) ≠ 0 by decide))
  constructor
  · apply mul_eq_zero.mp
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero ha h01) (mul_ne_zero h12 h02))
    linear_combination h₁
  · suffices (C - A) * (C - B) = 0 by simpa [sub_eq_zero] using this
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero ha h01) (mul_ne_zero h17 h70))
    linear_combination -h₂

theorem TripleEq.impossible (h : TripleEq x m A B C D E F)
    (hx : Function.Injective x) (hpos : ∀ i, 0 < x i)
    (hp : 0 < m 0 + m 7) (hn : m 1 + m 7 < 0) (hn' : m 2 + m 7 < 0) :
    False := by
  have h0 := diagonal_agree h hx hn'.ne 0 (.inl rfl)
  have h1 := diagonal_agree h hx hn'.ne 1 (.inr rfl)
  have hd := sub_ne_zero.mpr (hx.ne (show (0 : Fin 8) ≠ 1 by decide))
  have hE : E = A+B-D := by
    apply mul_right_cancel₀ hd
    linear_combination h1 - h0
  have hF : F = C := by
    apply mul_right_cancel₀ (hpos 7).ne'
    linear_combination -h0 - x 0*hE
  subst E F
  have hD : D = A ∨ D = B := by
    suffices (D-A)*(D-B) = 0 by simpa [sub_eq_zero] using this
    apply mul_right_cancel₀ (pow_ne_zero 2 hd)
    linear_combination swap_identity h hn.ne
  obtain ⟨he,hu,_⟩ := h 0 1 7 (by decide) (by decide) (by decide)
  have hneg : (A*x 0+B*x 1+C*x 7) * (D*x 0+(A+B-D)*x 1+C*x 7) < 0 := by
    apply neg_of_mul_neg_left _ hp.le
    rw [mul_assoc,← he,← mul_assoc,← sq]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hu) hn
  have hDA : D ≠ A := by
    intro heq
    rw [heq,add_sub_cancel_left,← sq] at hneg
    exact (sq_nonneg _).not_gt hneg
  have hDB := hD.resolve_left hDA
  subst D
  rw [add_sub_cancel_right] at h hneg
  obtain ⟨hAB,hC⟩ := triangle_constraints h hx hDA.symm hn.ne hn'.ne
  have hx0 := hpos 0
  have hx1 := hpos 1
  have hx7 := hpos 7
  rcases hAB with rfl | rfl <;> rcases hC with rfl | rfl <;>
    simp only [zero_mul,zero_add,add_zero,← mul_add,mul_mul_mul_comm,← sq] at hneg <;>
    exact hneg.not_ge (by positivity)

end SynchronousBinary.Tsirelson.Permute
