import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic

/-! Formal series tools for the binary polynomial prime-in-a-class argument.
The only evaluation of a nonpolynomial series below is absolutely convergent. -/
noncomputable section
namespace SynchronousBinary.Six.Word
open scoped Polynomial PowerSeries ComplexOrder
open Polynomial
namespace Distribution
abbrev Series := PowerSeries ℂ
abbrev coeff (n : ℕ) (f : Series) := PowerSeries.coeff n f
abbrev deriv (f : Series) := PowerSeries.derivative ℂ f

def coefficients {G : Type*} [Fintype G] [AddCommGroup G] (N : ℕ → G → ℕ) (χ : AddChar G ℂ) : Series :=
  PowerSeries.mk (fun n=>∑ g,(N n g : ℂ)*χ g)
def channel {G : Type*} (N : ℕ → G → ℕ) (g : G) : Series := PowerSeries.mk (fun n=>(N n g:ℂ))

lemma fourier_select {G : Type*} [Fintype G] [AddCommGroup G] (N : ℕ → G → ℕ) (g : G) :
    ∑ χ : AddChar G ℂ,PowerSeries.C (χ (-g))*coefficients N χ = PowerSeries.C (Fintype.card G:ℂ)*channel N g := by
  classical
  ext n
  simp only [map_sum,PowerSeries.coeff_C_mul,coefficients,channel,PowerSeries.coeff_mk,Finset.mul_sum]
  rw [Finset.sum_comm]; calc
    _ = ∑ j : G,(N n j:ℂ)*(∑ χ : AddChar G ℂ,χ (j-g)) := by apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro χ _; rw [sub_eq_add_neg,AddChar.map_add_eq_mul]; ring
    _ = _ := by simp only [AddChar.sum_apply_eq_ite,sub_eq_zero,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]; ring

lemma log_product {J : Type*} (F B : J → Series) (h : ∀ j,deriv (F j)=F j*B j) (s : Finset J) :
    deriv (∏ j∈s,F j)=(∏ j∈s,F j)*(∑ j∈s,B j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [deriv]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]; unfold deriv at ih h ⊢
    rw [Derivation.leibniz,ih,h]; change _*(_*_)+_*(_*_)=_; ring

/-- A polynomial with constant coefficient 1 cannot have a logarithmic
derivative all of whose coefficients are nonnegative, with one positive. -/
lemma infinite_of_positive_log (F B : Series) (one : coeff 0 F=1) (rel : deriv F=F*B)
    (pos : ∀ n,0≤coeff n B) (nonzero : ∃ k,0<coeff k B) (p : ℂ[X]) : (p:Series)≠F := by
  rintro rfl
  have pre (n : ℕ) : p.coeff (n+1)*(n+1)=∑ ij∈Finset.antidiagonal n,p.coeff ij.1*coeff ij.2 B := by
    have eq := congrArg (PowerSeries.coeff n) rel
    simpa only [deriv,PowerSeries.coeff_derivative,PowerSeries.coeff_mul,Polynomial.coeff_coe] using eq
  have pn (n) : 0≤p.coeff n := by
    induction n using Nat.strong_induction_on with
    | h n ih => cases n with
      | zero => rw [←Polynomial.coeff_coe,show PowerSeries.coeff 0 (p:Series)=1 from one]; exact zero_le_one
      | succ n =>
        have nn : 0≤p.coeff (n+1)*(n+1) := by rw [pre]; exact Finset.sum_nonneg (fun ij hij=>mul_nonneg (ih ij.1 (by have h := Finset.mem_antidiagonal.mp hij; omega)) (pos _))
        have inv : (0:ℂ)≤((n:ℂ)+1)⁻¹ := by rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,←Complex.ofReal_inv]; exact Complex.zero_le_real.mpr (by positivity)
        simpa only [mul_assoc,mul_inv_cancel₀ (by exact_mod_cast (by omega : n+1≠0) : (n:ℂ)+1≠0),mul_one] using mul_nonneg nn inv
  obtain ⟨k,pk⟩ := nonzero
  let d := p.natDegree
  have hp : p≠0 := by rintro rfl; simp [coeff] at one
  have lead : 0<p.coeff d := lt_of_le_of_ne (pn _) (Ne.symm (leadingCoeff_ne_zero.mpr hp))
  have single := Finset.single_le_sum (f := fun ij : ℕ × ℕ=>p.coeff ij.1*coeff ij.2 B)
    (fun ij (_ : ij∈Finset.antidiagonal (d+k))=>mul_nonneg (pn _) (pos _)) (show (d,k)∈Finset.antidiagonal (d+k) from Finset.mem_antidiagonal.mpr rfl)
  have contra := (mul_pos lead pk).trans_le single
  rw [←pre,coeff_eq_zero_of_natDegree_lt (by dsimp [d]; omega),zero_mul] at contra; exact contra.false

def sumAt (F : Series) (z : ℂ) := ∑' n,coeff n F*z^n
lemma sumAt_poly (p : ℂ[X]) (z : ℂ) : sumAt (p:Series) z=p.eval z := by
  rw [sumAt,tsum_eq_sum (s := p.support) (fun n hn=>by rw [coeff,Polynomial.coeff_coe,notMem_support_iff.mp hn,zero_mul])]
  simp only [coeff,Polynomial.coeff_coe]; exact (eval_eq_sum ..).symm
lemma sumAt_poly_mul (p : ℂ[X]) (F : Series) (z : ℂ) (h : Summable fun n=>‖coeff n F*z^n‖) :
    sumAt ((p:Series)*F) z=p.eval z*sumAt F z := by
  rw [←sumAt_poly p z]; unfold sumAt
  have poly : Summable (fun n=>‖coeff n (p:Series)*z^n‖) := summable_of_ne_finset_zero (s := p.support) (fun n hn=>by rw [coeff,Polynomial.coeff_coe,notMem_support_iff.mp hn,zero_mul,norm_zero])
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm poly h]; congr 1; funext n
  rw [coeff,PowerSeries.coeff_mul,Finset.sum_mul]; apply Finset.sum_congr rfl; intro ij hij
  rw [←Finset.mem_antidiagonal.mp hij,pow_add]; ring

end Distribution
end SynchronousBinary.Six.Word
