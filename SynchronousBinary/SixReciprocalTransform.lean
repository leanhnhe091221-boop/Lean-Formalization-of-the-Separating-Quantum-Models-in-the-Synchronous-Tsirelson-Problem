import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Clearing the denominator in `X^n P(X+X⁻¹)`. Coefficients at the two ends
are handled without division, including in characteristic two. -/
noncomputable section
namespace SynchronousBinary.Six.Word
open Polynomial
open scoped Polynomial
variable {K L : Type*} [Field K] [CommRing L]

/-- Reciprocal lift with specified half-degree. -/
def twist (n : ℕ) (p : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (n+1), C (p.coeff i)*X^(n-i)*(X^2+1)^i

lemma twist_eval (ι : K →+* L) (z y : L) (zy : z^2+1=z*y) (n : ℕ) (p : K[X]) (h : p.natDegree≤n) :
    (twist n p).eval₂ ι z=z^n*p.eval₂ ι y := by
  have ev : p.eval₂ ι y=∑ i∈Finset.range (n+1),ι (p.coeff i)*y^i := by
    conv_lhs => rw [p.as_sum_range' (n+1) (by omega)]
    simp only [eval₂_finsetSum,eval₂_monomial]
  rw [twist,eval₂_finsetSum,ev,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,eval₂_add,eval₂_one,zy,mul_pow]
  rw [show n=n-i+i from (Nat.sub_add_cancel le).symm, Nat.add_sub_cancel,pow_add]; ring

private lemma core_reflect (n : ℕ) : reflect (2*n) ((X^2+1 : K[X])^n)=(X^2+1)^n := by
  induction n with
  | zero => simp [reflect_one]
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ,reflect_mul _ _ _ _,ih]; congr 1
    · rw [reflect_add,reflect_one,reflect_monomial,revAt_le le_rfl,Nat.sub_self,pow_zero,add_comm]
    · calc _ ≤ n*(X^2+1 : K[X]).natDegree := natDegree_pow_le ..
           _ ≤ n*2 := by gcongr; compute_degree
           _ = _ := Nat.mul_comm ..
    · compute_degree

private lemma reflect_sum {I : Type*} (s : Finset I) (f : I → K[X]) (n : ℕ) :
    reflect n (∑ i∈s,f i)=∑ i∈s,reflect n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reflect_zero]
  | insert i t hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,reflect_add,ih]

lemma twist_reflect (n : ℕ) (p : K[X]) : reflect (2*n) (twist n p)=twist n p := by
  unfold twist; rw [reflect_sum]; apply Finset.sum_congr rfl; intro i hi
  have le : i≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have split : 2*n=2*(n-i)+2*i := by omega
  rw [mul_assoc,reflect_C_mul,split,reflect_mul _ _ _ _,core_reflect,reflect_monomial,revAt_le (by omega),show 2*(n-i)-(n-i)=n-i by omega]
  · simp only [natDegree_X_pow]; omega
  · calc _ ≤ i*(X^2+1 : K[X]).natDegree := natDegree_pow_le ..
         _ ≤ i*2 := by gcongr; compute_degree
         _ = _ := Nat.mul_comm ..

lemma twist_degree_le (n : ℕ) (p : K[X]) : (twist n p).natDegree≤2*n := by
  apply natDegree_sum_le_of_forall_le; intro i hi
  have le : i≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have power : ((X^2+1 : K[X])^i).natDegree≤2*i := by
    calc _ ≤ i*(X^2+1 : K[X]).natDegree := natDegree_pow_le ..
         _ ≤ i*2 := by gcongr; compute_degree
         _ = _ := Nat.mul_comm ..
  calc _ ≤ (C (p.coeff i)*X^(n-i)).natDegree+((X^2+1 : K[X])^i).natDegree := natDegree_mul_le
       _ ≤ (n-i)+2*i := Nat.add_le_add (by rw [C_mul_X_pow_eq_monomial]; exact natDegree_monomial_le _) power
       _ ≤ _ := by omega

lemma twist_const (n : ℕ) (p : K[X]) : (twist n p).coeff 0=p.coeff n := by
  classical
  rw [twist,finsetSum_coeff,Finset.sum_eq_single n]
  · rw [coeff_zero_eq_eval_zero]; simp
  · intro i hi ne; have h : n-i≠0 := by have := Finset.mem_range.mp hi; omega
    rw [coeff_zero_eq_eval_zero]; simp [h]
  · simp

lemma twist_monic (p : K[X]) (hp : p.Monic) : (twist p.natDegree p).Monic ∧ (twist p.natDegree p).natDegree=2*p.natDegree ∧
    (twist p.natDegree p).reverse=twist p.natDegree p := by
  let n := p.natDegree; let q := twist n p
  have r : reflect (2*n) q=q := twist_reflect n p
  have top : q.coeff (2*n)=1 := by
    have h := congrArg (fun z : K[X]=>z.coeff 0) r
    simp only [coeff_reflect,revAt_zero] at h; exact h.trans ((twist_const n p).trans hp.coeff_natDegree)
  have deg : q.natDegree=2*n := le_antisymm (twist_degree_le n p) (le_natDegree_of_ne_zero (top ▸ one_ne_zero))
  exact ⟨by change q.coeff q.natDegree=1; rw [deg,top],deg,by change reflect q.natDegree q=q; rw [deg,r]⟩

end SynchronousBinary.Six.Word
