import SynchronousBinary.Tsirelson.ArithmeticBlocks

/-! Specialization of a factorization at the base of a line. Functions
which agree eventually with polynomials in the line parameter can be
evaluated unambiguously at zero, even when branches collide there. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter Topology Polynomial

def AtBase (F : ℕ → ℂ) (x : ℚ) : Prop :=
  ∃ p : ℚ[X], p.eval 0 = x ∧ ∀ᶠ n : ℕ in atTop, F n = ((p.eval (n : ℚ) : ℚ) : ℂ)

namespace AtBase

variable {F G : ℕ → ℂ} {x y : ℚ}

theorem const (x : ℚ) : AtBase (fun _ => (x : ℂ)) x :=
  ⟨C x,eval_C,Eventually.of_forall fun _ => by simp⟩

theorem unique (hF : AtBase F x) (hG : AtBase G y) (h : F =ᶠ[atTop] G) : x = y := by
  obtain ⟨p,rfl,hp⟩ := hF
  obtain ⟨q,rfl,hq⟩ := hG
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp.and (hq.and h))
  have he : p = q := by
    apply eq_of_infinite_eval_eq
    have hi : Function.Injective (fun n : ℕ => ((n + N : ℕ) : ℚ)) :=
      fun i j h => Nat.add_right_cancel (Nat.cast_injective h)
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨n,rfl⟩
    obtain ⟨h₁,h₂,h₃⟩ := hN (n+N) (Nat.le_add_left _ _)
    exact Rat.cast_injective (h₁.symm.trans (h₃.trans h₂))
  rw [he]

theorem mul (hF : AtBase F x) (hG : AtBase G y) :
    AtBase (fun n => F n * G n) (x * y) := by
  obtain ⟨p,rfl,hp⟩ := hF
  obtain ⟨q,rfl,hq⟩ := hG
  refine ⟨p*q,eval_mul,?_⟩
  filter_upwards [hp,hq] with n hn hn'
  rw [hn,hn',eval_mul,Rat.cast_mul]

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℂ} {x : ι → ℚ}
    (h : ∀ i, AtBase (F i) (x i)) :
    AtBase (fun n => ∑ i ∈ s, F i n) (∑ i ∈ s, x i) := by
  choose p hp he using h
  refine ⟨∑ i ∈ s, p i, by simp only [eval_finsetSum,hp],?_⟩
  filter_upwards [(eventually_all_finset s).mpr (fun i _ => he i)] with n hn
  rw [eval_finsetSum,Rat.cast_sum]
  exact Finset.sum_congr rfl hn

end AtBase

def FactorAtBase (F : ℕ → ℂ[X]) (p : ℚ[X]) : Prop :=
  ∀ j, AtBase (fun n => (F n).coeff j) (p.coeff j)

theorem FactorAtBase.mul {F G : ℕ → ℂ[X]} {p q : ℚ[X]}
    (hF : FactorAtBase F p) (hG : FactorAtBase G q) :
    FactorAtBase (fun n => F n * G n) (p*q) := by
  intro j
  simp only [coeff_mul]
  exact AtBase.sum _ (F := fun i : ℕ × ℕ => fun n =>
    (F n).coeff i.1 * (G n).coeff i.2) fun i => (hF i.1).mul (hG i.2)

theorem FactorAtBase.unique {F G : ℕ → ℂ[X]} {p q : ℚ[X]}
    (hF : FactorAtBase F p) (hG : FactorAtBase G q) (he : F =ᶠ[atTop] G) : p = q := by
  ext j
  apply (hF j).unique (hG j)
  filter_upwards [he] with n hn
  rw [hn]

theorem factor_at_base {F : ℕ → ℂ[X]} {d : ℕ} (hF : ∀ n, (F n).Monic)
    (hd : ∀ n, (F n).natDegree = d)
    (hp : ∀ j, RationalPolynomialInfinity (fun n => (F n).coeff j)) :
    ∃ p : ℚ[X], p.Monic ∧ p.natDegree = d ∧ FactorAtBase F p := by
  choose q hq using hp
  let c := fun j => (q j).eval 0
  have hb (j : ℕ) : AtBase (fun n => (F n).coeff j) (c j) := ⟨q j,rfl,hq j⟩
  have hz (j : ℕ) (hj : d < j) : c j = 0 := by
    apply (hb j).unique (AtBase.const 0)
    filter_upwards with n
    rw [coeff_eq_zero_of_natDegree_lt ((hd n).trans_lt hj),Rat.cast_zero]
  have hone : c d = 1 := by
    apply (hb d).unique (AtBase.const 1)
    filter_upwards with n
    rw [← hd n,(hF n).coeff_natDegree,Rat.cast_one]
  let p : ℚ[X] := ∑ j ∈ Finset.range (d+1), C (c j) * X^j
  have hcoeff (j : ℕ) : p.coeff j = c j := by
    unfold p
    simp only [finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range]
    split
    · rfl
    next h => exact (hz j (by omega)).symm
  have hle : p.natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun j hj => (hcoeff j).trans (hz j hj)
  have h1 := (hcoeff d).trans hone
  exact ⟨p, monic_of_natDegree_le_of_coeff_eq_one d hle h1,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [h1]; exact one_ne_zero),
    fun j => by rw [hcoeff]; exact hb j⟩

end SynchronousBinary.Tsirelson.Word
