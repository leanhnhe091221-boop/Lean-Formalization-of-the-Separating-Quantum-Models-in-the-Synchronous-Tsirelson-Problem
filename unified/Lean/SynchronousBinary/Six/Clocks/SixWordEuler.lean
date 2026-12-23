import SynchronousBinary.Six.Clocks.SixWordLayers
import SynchronousBinary.Six.Analysis.SixPolynomialSeries

/-! Exact formal Euler factors for binary polynomials prime to X. Removing a
prime is an identity of graded sums, not an analytic infinite product. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Six.Word
open Polynomial Finset Distribution
open scoped Polynomial PowerSeries Classical
variable {G : Type*} [AddCommGroup G]

structure Code (G : Type*) [AddCommGroup G] where
  tag : Poly → G
  unit : tag 1=0
  mul : ∀ {p q},good p → good q → tag (p*q)=tag p+tag q

namespace Code
variable (A : Code G) (χ : AddChar G ℂ)
def stages (S : Finset Poly) : Series := PowerSeries.mk (fun n=>∑ p∈sift S n,χ (A.tag p))
lemma start (S : Finset Poly) (pr : ∀ p∈S,Irreducible p) : PowerSeries.constantCoeff (A.stages χ S)=1 := by
  simp [stages,sift_zero S pr,A.unit]
lemma sift_empty (n : ℕ) : sift ∅ n=layer n := by ext; simp [mem_sift,mem_layer]
lemma coeff_stages (n : ℕ) : coeff n (A.stages χ ∅)=∑ p∈layer n,χ (A.tag p) := by simp only [stages,Distribution.coeff,PowerSeries.coeff_mk,sift_empty]

/-- Local factor (without its inverse) and its negative logarithmic derivative. -/
def factor (m : ℕ) (a : ℂ) : Series := 1-PowerSeries.C a*PowerSeries.X^m
def jump (m : ℕ) (a : ℂ) : Series := PowerSeries.mk (fun n=>if m∣n+1 then (m:ℂ)*a^((n+1)/m) else 0)
lemma factor_coeff (F : Series) (m n : ℕ) (a : ℂ) : coeff n (F*factor m a)=coeff n F-a*(if m≤n then coeff (n-m) F else 0) := by
  rw [factor,mul_sub,mul_one,show F*(PowerSeries.C a*PowerSeries.X^m)=PowerSeries.C a*(F*PowerSeries.X^m) by ring,Distribution.coeff,map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_mul_X_pow']
lemma factor_const {m : ℕ} (hm : 0<m) (a : ℂ) : PowerSeries.constantCoeff (factor m a)=1 := by simp [factor,hm.ne']
lemma jump_factor {m : ℕ} (hm : 0<m) (a : ℂ) : deriv (factor m a)= -(factor m a*jump m a) := by
  ext n; rw [mul_comm,deriv,PowerSeries.coeff_derivative,map_neg]; change _= -coeff n (_*factor m a); rw [factor_coeff]
  simp only [factor,map_sub,PowerSeries.coeff_one,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow,Nat.succ_ne_zero,if_false,zero_sub,Distribution.coeff,jump,PowerSeries.coeff_mk]
  by_cases h : m≤n
  · have eq : n+1=(n-m+1)+m := by omega
    have he : n+1≠m := by omega
    rw [if_neg he,if_pos h]; by_cases dv : m∣n-m+1
    · rw [if_pos dv,show (n+1)/m=(n-m+1)/m+1 by rw [eq,Nat.add_div_right _ hm],if_pos (eq ▸ dvd_add dv (dvd_refl _)),pow_succ]; ring
    · rw [if_neg dv,if_neg (fun e=>dv (Nat.dvd_add_self_right.mp (eq ▸ e)))]; ring
  · rw [if_neg h]; by_cases e : n+1=m
    · subst m; rw [if_pos rfl,if_pos (dvd_refl _),Nat.div_self hm,pow_one]; push_cast; ring
    · rw [if_neg e,if_neg (fun dv=>e (le_antisymm (by omega) (Nat.le_of_dvd (by omega) dv)))]; ring

lemma stage_insert {S : Finset Poly} {p : Poly} (pr : ∀ t∈S,Irreducible t) (ne : p∉S) (ip : Irreducible p) (ok : good p) :
    A.stages χ (insert p S)=A.stages χ S * factor p.natDegree (χ (A.tag p)) := by
  ext n; change coeff n _=coeff n (_*factor _ _); rw [factor_coeff]
  simp only [stages,Distribution.coeff,PowerSeries.coeff_mk]
  let Z := sift S n; let v (z : Poly) := χ (A.tag z)
  have des : sift (insert p S) n=Z.filter (fun t=>¬p∣t) := by ext z; simp [Z,mem_sift,and_left_comm,and_comm]
  have total := sum_filter_add_sum_filter_not Z (fun t=>p∣t) v
  rw [des]; change (∑ z∈Z.filter (fun t=>¬p∣t),v z)=_
  by_cases le : p.natDegree≤n
  · have cut : (∑ z∈Z.filter (fun t=>p∣t),v z)=χ (A.tag p)*(∑ z∈sift S (n-p.natDegree),v z) := by
      rw [show Z=sift S n from rfl,sift_divisible pr ne ip ok le,sum_image (by intro x hx y hy e; exact mul_left_cancel₀ ip.ne_zero e),Finset.mul_sum]
      exact sum_congr rfl (fun t ht=>by change χ (A.tag (p*t))=_; rw [A.mul ok (mem_sift.mp ht).2.1,AddChar.map_add_eq_mul])
    rw [if_pos le,←cut]; linear_combination total
  · have empty : Z.filter (fun t=>p∣t)=∅ := by apply eq_empty_iff_forall_notMem.mpr; intro z h; obtain ⟨s,dv⟩ := mem_filter.mp h; obtain ⟨d,g,_⟩ := mem_sift.mp s; exact le ((natDegree_le_of_dvd dv (good_ne g)).trans d.le)
    rw [if_neg le,mul_zero,sub_zero]; simpa only [empty,sum_empty,zero_add] using total

end Code
end SynchronousBinary.Six.Word
