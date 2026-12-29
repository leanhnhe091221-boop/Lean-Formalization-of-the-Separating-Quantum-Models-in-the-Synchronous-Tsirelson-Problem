import SynchronousBinary.Tsirelson.Word
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! The simultaneous sieve for integer lines in Appendix A.3.
The proof applies to any finite number of coordinates. -/
set_option autoImplicit false
namespace SynchronousBinary.Tsirelson.Word
open Finset

variable {ι : Type*} [Fintype ι] (a k : ι → ℕ)

/-- At a large prime each primitive coordinate excludes at most one
residue. Pigeonholing the offending coordinate gives a common good residue. -/
theorem good_residue (hc : ∀ i, Nat.Coprime (a i) (k i))
    (q : ℕ) (hq : Nat.Prime q) (hlarge : Fintype.card ι < q) :
    ∃ r : ℕ, ∀ i, ¬ q ∣ a i + r * k i := by
  by_contra! h
  have ht : ∀ x : Fin q, ∃ i, q ∣ a i + x.val * k i := fun x => h x.val
  choose f hf using ht
  obtain ⟨x,y,hxy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa)
  have hx := hf x
  rw [he] at hx
  have hqk : ¬ q ∣ k (f y) := by
    intro hk
    have hqa := (Nat.dvd_add_left (dvd_mul_of_dvd_right hk x.val)).mp hx
    exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt hqa hk (hc (f y))
  have hmod : a (f y) + x.val * k (f y) ≡ a (f y) + y.val * k (f y) [MOD q] :=
    (Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr (hf y)).symm
  have hr := Nat.ModEq.cancel_right_of_coprime (hq.coprime_iff_not_dvd.mpr hqk)
    (hmod.add_left_cancel' _)
  exact hxy (Fin.ext (hr.eq_of_lt_of_lt x.isLt y.isLt))

omit [Fintype ι] in
/-- A common divisor of two coordinates divides the determinant of the
two affine functions. Working modulo q avoids signed subtraction. -/
theorem collision {q n : ℕ} {i j : ι}
    (hi : q ∣ a i + n*k i) (hj : q ∣ a j + n*k j) :
    a i * k j ≡ a j * k i [MOD q] := by
  have h : (a i + n*k i)*k j ≡ (a j + n*k j)*k i [MOD q] :=
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hi _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hj _)).symm
  rw [add_mul, add_mul, mul_right_comm n (k j)] at h
  exact h.add_right_cancel' _

/-- The entire arithmetic progression consists of pairwise coprime
coordinates. For eight labels the small-prime hypothesis follows from
aᵢ ≡ 1 (mod 210). -/
theorem coprime_progression (hc : ∀ i, Nat.Coprime (a i) (k i))
    (hs : ∀ q, Nat.Prime q → q ≤ Fintype.card ι → ∀ i, ¬ q ∣ a i)
    (hd : ∀ i j, i ≠ j → a i * k j ≠ a j * k i) :
    ∃ r M : ℕ, 0 < M ∧ ∀ n : ℕ,
      Pairwise fun i j => Nat.Coprime (a i + (r+n*M)*k i) (a j + (r+n*M)*k j) := by
  classical
  let B := (∑ i, a i) * (∑ j, k j)
  let T := (range (B+1)).filter Nat.Prime
  have hp : ∀ q ∈ T, Nat.Prime q := fun _ h => (mem_filter.mp h).2
  have ht : ∀ q, ∃ x : ℕ, q ∈ T → ∀ i, ¬ q ∣ a i + x * k i := by
    intro q
    by_cases hq : q ∈ T
    · by_cases hsmall : q ≤ Fintype.card ι
      · exact ⟨0, fun _ i => by simpa using hs q (hp q hq) hsmall i⟩
      obtain ⟨x,hx⟩ := good_residue a k hc q (hp q hq) (lt_of_not_ge hsmall)
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun h => (hq h).elim⟩
  choose x hx using ht
  obtain ⟨r,hr⟩ := Nat.chineseRemainderOfFinset x id T
    (fun q h => (hp q h).ne_zero) (fun q hq s hsq ne =>
      (Nat.coprime_primes (hp q hq) (hp s hsq)).mpr ne)
  let M := ∏ q ∈ T, q
  refine ⟨r,M,prod_pos (fun q hq => (hp q hq).pos), ?_⟩
  intro n i j hij
  apply Nat.coprime_of_dvd
  intro q hq hi hj
  have hsmall : q ≤ B := by
    by_contra! hbig
    have hbound (u v : ι) : a u * k v < q := by
      apply lt_of_le_of_lt _ hbig
      exact Nat.mul_le_mul
        (single_le_sum (f := a) (fun l _ => Nat.zero_le (a l)) (mem_univ u))
        (single_le_sum (f := k) (fun l _ => Nat.zero_le (k l)) (mem_univ v))
    exact hd i j hij ((collision a k hi hj).eq_of_lt_of_lt (hbound i j) (hbound j i))
  have hqT : q ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega), hq⟩
  have hqM : q ∣ M := dvd_prod_of_mem id hqT
  have hmod : r + n * M ≡ x q [MOD q] := by
    have hz := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hqM n)).add_left r
    rw [add_zero] at hz
    exact hz.trans (hr q hqT)
  have he := (hmod.mul_right (k i)).add_left (a i)
  exact hx q hqT i ((he.dvd_iff (dvd_refl q)).mp hi)

theorem eight_coprime_progression (b d : Fin 8 → ℕ)
    (hb : ∀ i, b i ≡ 1 [MOD 210])
    (hc : ∀ i, Nat.Coprime (b i) (d i))
    (hd : ∀ i j, i ≠ j → b i * d j ≠ b j * d i) :
    ∃ r M : ℕ, 0 < M ∧ ∀ n : ℕ,
      Pairwise fun i j => Nat.Coprime (b i+(r+n*M)*d i) (b j+(r+n*M)*d j) := by
  apply coprime_progression b d hc _ hd
  intro q hq hsmall i hqi
  rw [Fintype.card_fin] at hsmall
  have hdiv : q ∣ 210 := by
    interval_cases q <;> first | decide | contradiction
  have hq1 := ((hb i).dvd_iff hdiv).mp hqi
  exact hq.ne_one (Nat.eq_one_of_dvd_one hq1)

end SynchronousBinary.Tsirelson.Word
