import SynchronousBinary.Tsirelson.Permute
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Basic

/-! The simple branch points in Appendix A.1 give independent square
classes in the rational function field. Each selected divisor has
odd vanishing order one at a point where all the other divisors are units. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute
open Polynomial
set_option maxHeartbeats 950000

variable {ι F K : Type*} [Field F] [Field K]

theorem nonsquare_of_simple_root {P : F[X]} {x : F}
    (hx : P.eval x = 0) (hd : P.derivative.eval x ≠ 0) : ¬ IsSquare P := by
  rintro ⟨q,rfl⟩
  have hq : q.eval x = 0 := mul_self_eq_zero.mp (by simpa only [eval_mul] using hx)
  apply hd
  simp [derivative_mul,hq]

def Isolated (D : ι → F[X]) : Prop :=
  ∀ i, ∃ x : F, (D i).eval x = 0 ∧ (D i).derivative.eval x ≠ 0 ∧
    ∀ j, j ≠ i → (D j).eval x ≠ 0

theorem Isolated.nonsquare {D : ι → F[X]} (h : Isolated D)
    (s : Finset ι) (hs : s.Nonempty) : ¬ IsSquare (∏ i ∈ s, D i) := by
  classical
  obtain ⟨i,hi⟩ := hs
  obtain ⟨x,hx,hd,hn⟩ := h i
  rw [← Finset.mul_prod_erase s D hi]
  refine nonsquare_of_simple_root (x:=x) (by rw [eval_mul,hx,zero_mul]) ?_
  rw [derivative_mul,eval_add,eval_mul,eval_mul,hx,zero_mul,add_zero,eval_prod]
  exact mul_ne_zero hd (Finset.prod_ne_zero_iff.mpr fun j hj => hn j (Finset.mem_erase.mp hj).1)

theorem Isolated.independent {E : Type*} [Field E] {D : ι → F[X]}
    (φ : F →+* E) (h : Isolated (fun i => (D i).map φ))
    (K : Type*) [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    (s : Finset ι) (hs : s.Nonempty) : ¬ IsSquare (∏ i ∈ s, algebraMap F[X] K (D i)) := by
  rw [← map_prod]
  rintro ⟨z,hz⟩
  have hint : IsIntegral F[X] (z ^ 2) := by
    rw [sq,← hz]
    exact isIntegral_algebraMap
  obtain ⟨q,hq⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (IsIntegral.of_pow (by decide : 0 < 2) hint)
  have hD : (∏ i ∈ s, D i) = q*q := by
    apply IsFractionRing.injective F[X] K
    rw [map_mul,hq,hz]
  apply h.nonsquare s hs
  refine ⟨q.map φ,?_⟩
  rw [← Polynomial.map_prod,hD,Polynomial.map_mul]

def linearFactor (m : F) : F[X] := 1 + C m * X

theorem linearFactor_at {m : F} (hm : m ≠ 0) (n : F) :
    (linearFactor n).eval (-m⁻¹) = 0 ↔ n = m := by
  simp only [linearFactor,eval_add,eval_one,eval_mul,eval_C,eval_X,mul_neg,← sub_eq_add_neg]
  rw [sub_eq_zero,eq_comm,← div_eq_mul_inv,div_eq_iff hm,one_mul]

theorem isolated_pair (a m n : ι → F) (ha : ∀ i, a i ≠ 0) (hm : ∀ i, m i ≠ 0)
    (hi : Function.Injective m) (hn : ∀ i j, n j ≠ m i) :
    Isolated (fun i => C (a i) * (linearFactor (m i) * linearFactor (n i))) := by
  intro i
  let x := -(m i)⁻¹
  have hzero : (linearFactor (m i)).eval x = 0 := (linearFactor_at (hm i) _).mpr rfl
  have hne (j) : (linearFactor (n j)).eval x ≠ 0 :=
    mt (linearFactor_at (hm i) _).mp (hn i j)
  refine ⟨x,by simp [hzero],?_,?_⟩
  · have hder : derivative (linearFactor (m i)) = C (m i) := by simp [linearFactor]
    simp only [derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_add,eval_C,
      hder,hzero,add_zero]
    exact mul_ne_zero (ha i) (mul_ne_zero (hm i) (hne i))
  intro j hj
  simp only [eval_mul,eval_C]
  exact mul_ne_zero (ha j) (mul_ne_zero
    (mt (linearFactor_at (hm i) _).mp (hi.ne hj)) (hne j))

/-- A two-site discriminant as polynomial in the perturbation parameter. -/
def disc (a b c : F) : F[X] := (C a + C b * X)^2 + C c * X^2

theorem disc_factor {a b z : ℂ} (ha : a ≠ 0) :
    disc a b (z^2) = C (a^2) *
      (linearFactor ((b + Complex.I*z)/a) * linearFactor ((b - Complex.I*z)/a)) := by
  have hF (w : ℂ) : C a * linearFactor (w/a) = (C a + C w * X) := by
    rw [linearFactor,mul_add,mul_one,← mul_assoc,← map_mul,mul_div_cancel₀ _ ha]
  rw [disc,map_pow,map_pow,sq (C a),mul_mul_mul_comm,hF,hF,map_add,map_sub,map_mul]
  have hI : (C Complex.I)^2 = (-1:ℂ[X]) := by
    rw [← map_pow,Complex.I_sq,map_neg,map_one]
  linear_combination (C z)^2 * X^2 * hI

/-- For positive squared edge amplitudes, distinct real slopes separate
both conjugate branch points of one block from every other block. -/
theorem isolated_real_disc (a b c : ι → ℝ) (ha : ∀ i, a i ≠ 0) (hc : ∀ i, 0 < c i)
    (hi : Function.Injective (fun i => b i / a i)) :
    Isolated (fun i => disc (a i:ℂ) (b i:ℂ) (c i:ℂ)) := by
  let r := fun i => Real.sqrt (c i / a i ^ 2)
  have hr (i) : 0 < r i := Real.sqrt_pos.mpr (div_pos (hc i) (sq_pos_of_ne_zero (ha i)))
  let m := fun i => (b i / a i:ℝ) + Complex.I * (r i:ℂ)
  let n := fun i => (b i / a i:ℝ) - Complex.I * (r i:ℂ)
  have hm (i) : (m i).im = r i := by simp [m]
  have hn (i) : (n i).im = -r i := by simp [n]
  have ham (i) : (a i:ℂ) ≠ 0 := by exact_mod_cast ha i
  have hf : (fun i => disc (a i:ℂ) (b i:ℂ) (c i:ℂ)) =
      fun i => C ((a i:ℂ)^2) * (linearFactor (m i) * linearFactor (n i)) := by
    funext i
    have hsq : ((r i:ℂ) * (a i:ℂ))^2 = (c i:ℂ) := by
      have hs : (r i * a i)^2 = c i := by
        unfold r
        rw [mul_pow,Real.sq_sqrt (div_nonneg (hc i).le (sq_nonneg _)),
          div_mul_cancel₀ _ (pow_ne_zero _ (ha i))]
      exact_mod_cast hs
    have hplus : ((b i:ℂ) + Complex.I * ((r i:ℂ) * (a i:ℂ))) / (a i:ℂ) = m i := by
      simp only [m,Complex.ofReal_div]
      field_simp [ham i]
    have hminus : ((b i:ℂ) - Complex.I * ((r i:ℂ) * (a i:ℂ))) / (a i:ℂ) = n i := by
      simp only [n,Complex.ofReal_div]
      field_simp [ham i]
    rw [← hsq,disc_factor (ham i),hplus,hminus]
  rw [hf]
  refine isolated_pair _ _ _ (fun i => pow_ne_zero _ (ham i)) ?_ ?_ ?_
  · intro i hi'
    have hc' := hm i
    rw [hi',Complex.zero_im] at hc'
    exact (hr i).ne hc'
  · intro i j he
    apply hi
    simpa [m] using congrArg Complex.re he
  · intro i j he
    have ht := congrArg Complex.im he
    rw [hn,hm] at ht
    linarith only [ht,hr i,hr j]

end SynchronousBinary.Tsirelson.Permute
