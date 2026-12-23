import SynchronousBinary.Six.Clocks.SixWordEuler
import SynchronousBinary.Six.Analysis.SixPrimeClassPole
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Inverse

/-! From the finite polynomial sieve to the exact logarithmic derivative in
every coefficient class. Each coefficient requires only finitely many primes. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
noncomputable section
namespace SynchronousBinary.Six.Word.Code
open Polynomial Finset Distribution
open scoped Polynomial PowerSeries Classical ComplexOrder
variable {G : Type*} [AddCommGroup G] (A : Code G)

def weights (n : ℕ) (g : G) : ℕ := ∑ p∈primes (n+1),
  if p.natDegree∣n+1 ∧ ((n+1)/p.natDegree) • A.tag p=g then p.natDegree else 0

private lemma restricted (χ : AddChar G ℂ) (S : Finset Poly) (pr : ∀ p∈S,Irreducible p ∧ good p) : A.stages χ S=A.stages χ ∅*∏ p∈S,factor p.natDegree (χ (A.tag p)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s h ih =>
    have mem := pr p (mem_insert_self ..); have rest := fun t (ht : t∈s) => pr t (mem_insert_of_mem ht)
    rw [A.stage_insert χ (fun t ht=>(rest t ht).1) h mem.1 mem.2,ih rest,prod_insert h]; ring

variable [Fintype G]
private lemma local_weights (χ : AddChar G ℂ) {n N : ℕ} (hn : n+1≤N) :
    coeff n (coefficients A.weights χ)=coeff n (∑ p∈primes N,jump p.natDegree (χ (A.tag p))) := by
  have sub : primes (n+1) ⊆ primes N := fun p hp=>mem_primes.mpr ⟨(mem_primes.mp hp).1.trans hn,(mem_primes.mp hp).2⟩
  simp only [Distribution.coeff,coefficients,PowerSeries.coeff_mk,weights,Nat.cast_sum,Finset.sum_mul,map_sum,jump]
  rw [Finset.sum_comm]; apply Eq.trans _ (Finset.sum_subset sub ?_)
  · apply sum_congr rfl; intro p hp
    by_cases dv : p.natDegree∣n+1
    · simp only [dv,true_and,if_true]; simp [ite_mul,AddChar.map_nsmul_eq_pow]
    · simp [dv]
  · intro p hp out; have d : n+1<p.natDegree := by by_contra! le; exact out (mem_primes.mpr ⟨le,(mem_primes.mp hp).2⟩)
    rw [if_neg (fun h=> (not_le.mpr d) (Nat.le_of_dvd (by omega) h))]

lemma exact_log_derivative (χ : AddChar G ℂ) : deriv (A.stages χ ∅)=A.stages χ ∅*coefficients A.weights χ := by
  ext n
  let P := primes (n+1); let L := A.stages χ ∅; let S := A.stages χ P
  let D := ∏ p∈P,factor p.natDegree (χ (A.tag p)); let J := ∑ p∈P,jump p.natDegree (χ (A.tag p))
  have ok (p) (hp : p∈P) := (mem_primes.mp hp).2
  have e : S=L*D := A.restricted χ P ok
  have dD : deriv D=D*(-J) := by
    have log' (s : Finset Poly) (pr : ∀ t∈s,Irreducible t) : deriv (∏ p∈s,factor p.natDegree (χ (A.tag p)))=(∏ p∈s,factor p.natDegree (χ (A.tag p)))*(-∑ p∈s,jump p.natDegree (χ (A.tag p))) := by
      induction s using Finset.induction_on with
      | empty => simp [deriv]
      | insert p s hp ih =>
        have rest := fun t (ht : t∈s)=>pr t (mem_insert_of_mem ht)
        rw [prod_insert hp,sum_insert hp,deriv,Derivation.leibniz,←deriv,←deriv,ih rest,jump_factor (pr p (mem_insert_self ..)).natDegree_pos]; change _*(_*_)+_*(-(_*_))=_; ring
    exact log' P (fun t ht=>(ok t ht).1)
  have derivative : deriv S=D*(deriv L-L*J) := by rw [e,deriv,Derivation.leibniz,←deriv,←deriv,dD]; change _*(_*_)+_*_= _; ring
  have van : PowerSeries.X^(n+1)∣deriv S := by
    apply PowerSeries.X_pow_dvd_iff.mpr; intro k hk; rw [deriv,PowerSeries.coeff_derivative]; simp only [S,stages,PowerSeries.coeff_mk]
    rw [show sift P (k+1)=∅ from sift_small (by omega) (by omega),sum_empty,zero_mul]
  have one : PowerSeries.constantCoeff D=1 := by dsimp only [D]; rw [map_prod]; exact Finset.prod_eq_one (fun p hp=>factor_const (ok p hp).1.natDegree_pos _)
  have unit : IsUnit D := PowerSeries.isUnit_iff_constantCoeff.mpr (one ▸ isUnit_one)
  rw [derivative] at van
  have van' : PowerSeries.X^(n+1)∣deriv L-L*J := by
    obtain ⟨u,hu⟩ := unit; rw [←hu] at van
    exact dvd_trans van ⟨↑u⁻¹,by rw [mul_comm (u:Series),mul_assoc,Units.mul_inv, mul_one]⟩
  have z := PowerSeries.X_pow_dvd_iff.mp van' n (by omega)
  rw [map_sub,sub_eq_zero] at z
  change PowerSeries.coeff n (deriv L)=_; rw [z,PowerSeries.coeff_mul,PowerSeries.coeff_mul]; apply sum_congr rfl; intro ij hij
  exact congrArg (PowerSeries.coeff ij.1 L * ·) ((A.local_weights χ (n := ij.2) (N := n+1) (by have h := mem_antidiagonal.mp hij; omega)).symm)

omit [Fintype G] in
private lemma principal_series : ((1-C 2*X:ℂ[X]):Series)*A.stages (0:AddChar G ℂ) ∅=(↑(1-X:ℂ[X]):Series) := by
  let L := A.stages (0:AddChar G ℂ) ∅
  have h (n : ℕ) : coeff n L=(layer n).card := by rw [show L=A.stages _ ∅ from rfl,A.coeff_stages]; simp
  have e : ((1-C 2*X:ℂ[X]):Series)=factor 1 2 := by simp only [factor,pow_one,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X]
  ext n; rw [e,mul_comm]; change coeff n (L*factor 1 2)=_; rw [factor_coeff,h,Polynomial.coeff_coe,coeff_sub,coeff_X,Polynomial.coeff_one]
  cases n with
  | zero => simp [layer_zero]
  | succ n => rw [if_pos (by omega),Nat.add_sub_cancel,h,layer_card]; cases n with
              | zero => simp [layer_zero]; norm_num
              | succ k => rw [layer_card,pow_succ]; push_cast; simp; ring

def law (N : ℕ) (uniform : ∀ χ : AddChar G ℂ,χ≠0 → ∀ n,N≤n → (∑ p∈layer n,χ (A.tag p))=0) : EulerLaw G := by
  refine ⟨(fun χ=>A.stages χ ∅),A.weights,fun χ=>PowerSeries.trunc N (A.stages χ ∅),fun χ=>A.start χ ∅ (by simp),A.principal_series,?_,A.exact_log_derivative,?_⟩
  · intro χ ne; ext n; rw [Polynomial.coeff_coe,PowerSeries.coeff_trunc]; split_ifs with lt
    · rfl
    · exact (uniform χ ne n (Nat.le_of_not_gt lt)).symm.trans (A.coeff_stages χ n).symm
  · let k := Fintype.card G; have kp : 0<k := Fintype.card_pos
    let p := (X+1:Poly); have d : p.natDegree=1 := by dsimp [p]; compute_degree; norm_num
    have h : Irreducible p := irreducible_of_degree_eq_one (by dsimp [p]; compute_degree; norm_num)
    have ind : p∈primes (k-1+1) := mem_primes.mpr ⟨by omega,h,by simp [good,p]⟩
    have e : ((k-1+1)/p.natDegree) • A.tag p=0 := by rw [d,Nat.div_one,Nat.sub_add_cancel kp]; exact card_nsmul_eq_zero
    refine ⟨k-1,lt_of_lt_of_le (a := 0) (b := p.natDegree) (by omega) ?_⟩
    let v (t : Poly) := if t.natDegree∣k-1+1 ∧ ((k-1+1)/t.natDegree) • A.tag t=0 then t.natDegree else 0
    have v0 : v p=p.natDegree := if_pos ⟨by rw [d]; exact one_dvd _,e⟩
    exact v0 ▸ (Finset.single_le_sum (f := v) (fun t _=>Nat.zero_le _) ind)

end SynchronousBinary.Six.Word.Code
