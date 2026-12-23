import SynchronousBinary.Six.Clocks.SixWordEulerLaw
import Mathlib.Analysis.SpecificLimits.Normed

/-! Prime powers of exponent at least two have summable weight at the binary
pole. Consequently every equidistributed multiplicative class contains
irreducibles of unbounded degree. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word.Code
open Finset Polynomial Filter Distribution
open scoped Polynomial Topology ComplexOrder Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] (A : Code G)

omit [Fintype G] in
private lemma bound_if_no_prime (g : G) {n : ℕ} (absent : ∀ p∈primes (n+1),p.natDegree=n+1 → A.tag p≠g) :
    A.weights n g≤(n+1)*2^((n+1)/2+1) := by
  let k := (n+1)/2; let s := primes (n+1)
  let f (p : Poly) := if p.natDegree∣n+1 ∧ ((n+1)/p.natDegree) • A.tag p=g then p.natDegree else 0
  have supp (p : Poly) (hp : p∈s) (out : p∉box k) : f p=0 := by
    apply if_neg; rintro ⟨dvd,tag⟩
    have m := (mem_primes.mp hp).1; have d : k<p.natDegree := lt_of_not_ge (fun le=>out (mem_box.mpr le))
    obtain ⟨j,eq⟩ := dvd
    have le : j≤1 := by by_contra! h; have t := Nat.mul_le_mul_left p.natDegree (show 2≤j from h); dsimp only [k] at d; omega
    have je : j=1 := by
      by_contra z
      have jz : j=0 := by omega
      simp [jz] at eq
    rw [je,mul_one] at eq; have nz := (mem_primes.mp hp).2.1.natDegree_pos
    exact absent p hp eq.symm (by rwa [eq,Nat.div_self nz,one_smul] at tag)
  calc A.weights n g = ∑ p∈s.filter (·∈box k),f p := (sum_subset (filter_subset ..) (fun p hp hn=>supp p hp (fun h=>hn (mem_filter.mpr ⟨hp,h⟩)))).symm
       _ ≤ ∑ _p∈s.filter (·∈box k),(n+1) := by apply sum_le_sum; intro p h; change f p≤n+1; unfold f; split_ifs; exact (mem_primes.mp (mem_filter.mp h).1).1; omega
       _ ≤ (box k).card*(n+1) := by rw [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ (card_le_card (fun p h=>(mem_filter.mp h).2))
       _ ≤ _ := by rw [Nat.mul_comm]; apply Nat.mul_le_mul_left; exact (card_image_le (s := univ) (f := ofFn (R := Bit) (k+1))).trans (by simp [Fintype.card_pi,ZMod.card,k])

private lemma half_estimate (n : ℕ) : (2:ℝ)^((n+1)/2+1)≤2*(3/2:ℝ)^(n+1) := by
  rw [pow_succ']; apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc (2:ℝ)^((n+1)/2) ≤ ((3/2:ℝ)^2)^((n+1)/2) := by gcongr; norm_num
       _ ≤ _ := by rw [←pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Dirichlet infinitude for binary coefficient classes. Uniformity is an exact
finite counting condition on *all* good polynomials; it is not a hypothesis
about primes or their frequency. -/
theorem exists_prime_above (N : ℕ) (uniform : ∀ χ : AddChar G ℂ,χ≠0 → ∀ n,N≤n → (∑ p∈layer n,χ (A.tag p))=0)
    (g : G) (b : ℕ) : ∃ p : Poly,Irreducible p ∧ good p ∧ b<p.natDegree ∧ A.tag p=g := by
  by_contra! no
  let L := A.law N uniform
  apply L.nonsummable_channel g
  have v : Summable (fun n : ℕ=>3*((n:ℝ)+1)*(3/4:ℝ)^n) := by
    have lin := summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖(3/4:ℝ)‖<1 by norm_num)
    have con := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤3/4) (by norm_num : (3/4:ℝ)<1)
    apply ((lin.add con).mul_left 3).congr; intro n; change 3*((n:ℝ)^1*(3/4:ℝ)^n+(3/4:ℝ)^n)=_; rw [pow_one]; ring
  apply Summable.of_norm_bounded_eventually v
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop b] with n hn
  have bd := A.bound_if_no_prime g (n := n) (fun p hp deg=>no p (mem_primes.mp hp).2.1 (mem_primes.mp hp).2.2 (by omega))
  change ‖‖PowerSeries.coeff n (channel A.weights g)*(2:ℂ)⁻¹^n‖‖≤_
  rw [Real.norm_of_nonneg (norm_nonneg _),channel,PowerSeries.coeff_mk,norm_mul,norm_pow,norm_inv,Complex.norm_two,Complex.norm_natCast]
  calc _ ≤ (((n:ℝ)+1)*(2:ℝ)^((n+1)/2+1))*(2:ℝ)⁻¹^n := by gcongr; exact_mod_cast bd
       _ ≤ (((n:ℝ)+1)*(2*(3/2:ℝ)^(n+1)))*(2:ℝ)⁻¹^n := by gcongr; exact half_estimate n
       _ = _ := by rw [pow_succ,show (3/4:ℝ)=(3/2)*2⁻¹ by norm_num,mul_pow]; ring

end SynchronousBinary.Six.Word.Code
