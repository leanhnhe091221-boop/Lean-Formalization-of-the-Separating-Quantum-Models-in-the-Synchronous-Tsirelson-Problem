import SynchronousBinary.Tsirelson.WordProgression
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! An elementary quantitative inclusion-exclusion bound for the parity grid
in Lemma 10.2. No estimate for the prime counting function is needed. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Sieve
open Finset

theorem multiples {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (∑ x ∈ range n, if d ∣ x+1 then (1 : ℝ) else 0) = ↑(n/d : ℕ) := by
  let f := fun y : ℕ => (y+1)*d-1
  have hf (y : ℕ) : f y + 1 = (y+1)*d := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos y) hd)
  have hinj : Function.Injective f := by
    intro x y h
    have he := hf x
    rw [h,hf] at he
    exact (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hd he)).symm
  have hs : (range n).filter (fun x => d ∣ x+1) = (range (n/d)).image f := by
    ext x
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hx,y,hy⟩
      rw [mul_comm] at hy
      cases y with
      | zero => simp at hy
      | succ y =>
        refine ⟨y,(Nat.le_div_iff_mul_le hd).mpr ?_,?_⟩
        · rw [← hy]; omega
        · rw [show f y = _ from (Nat.eq_sub_of_add_eq (hf y)),← hy]; omega
    · rintro ⟨y,hy,rfl⟩
      have he := hf y
      have ha : (y+1)*d ≤ n := (Nat.le_div_iff_mul_le hd).mp hy
      exact ⟨by omega, he.symm ▸ dvd_mul_left d (y+1)⟩
  rw [← sum_filter,hs,sum_const,card_image_of_injective _ hinj,card_range,nsmul_eq_mul,mul_one]

theorem contribution (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    (∑ x ∈ range n, ∏ p ∈ s, (if p ∣ x+1 then (-1 : ℝ) else 0)) =
      (-1 : ℝ)^s.card * ↑(n / ∏ p ∈ s, p : ℕ) := by
  rw [← multiples (prod_pos (fun p h => (hp p h).pos)),mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hd : (∏ p ∈ s, p) ∣ x+1
  · rw [if_pos hd,mul_one,← prod_const]
    exact prod_congr rfl fun p h => if_pos ((dvd_prod_of_mem id h).trans hd)
  · rw [if_neg hd,mul_zero]
    by_contra he
    apply hd
    clear hd
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p t hpt ih =>
      rw [prod_insert hpt] at he ⊢
      have ht : ∀ q ∈ t, Nat.Prime q := fun q h => hp q (mem_insert_of_mem h)
      have hc : p.Coprime (∏ q ∈ t, q) :=
        Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes (hp p (mem_insert_self _ _)) (ht q hq)).mpr
            (fun h => hpt (h.symm ▸ hq))
      refine hc.mul_dvd_of_dvd_of_dvd ?_ (ih ht (right_ne_zero_of_mul he))
      by_contra h
      simp [h] at he

def count (s : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ x ∈ range n, ∏ p ∈ s, (1 + (if p ∣ x+1 then (-1 : ℝ) else 0))

def density (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 + -(p : ℝ)⁻¹)

theorem count_error (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    |count s n - density s * n| ≤ (2 : ℝ)^s.card := by
  unfold count density
  simp_rw [prod_one_add]
  rw [sum_comm,sum_mul,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _t ∈ s.powerset, (1 : ℝ) := by
      refine sum_le_sum fun t ht => ?_
      have hpt : ∀ p ∈ t, Nat.Prime p := fun p h => hp p (mem_powerset.mp ht h)
      rw [contribution t hpt,prod_neg,prod_inv_distrib,← Nat.cast_prod,mul_assoc,
        ← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      let d := ∏ p ∈ t, p
      have hd : 0 < d := prod_pos (fun p h => (hpt p h).pos)
      have hd' : 0 < (d : ℝ) := by positivity
      have h₁ : (↑(n/d : ℕ) : ℝ) * d ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
      have h₂ : (n : ℝ) < d * (↑(n/d : ℕ) + 1 : ℝ) := by
        exact_mod_cast Nat.lt_mul_div_succ n hd
      rw [← div_eq_inv_mul]
      apply abs_le.mpr
      constructor
      · rw [le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ hd']; linarith
      · linarith [(le_div_iff₀ hd').mpr h₁]
    _ = _ := by simp

theorem exists_coprime (K n : ℕ) (hK : 0 < K) :
    ∃ u : ℕ, n < u ∧ u ≤ n + 3*4^K.primeFactors.card ∧ Nat.Coprime u K := by
  let s := K.primeFactors
  have hp : ∀ p ∈ s, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors h
  have hbound : ((1 : ℝ)/2)^s.card ≤ density s := by
    rw [← prod_const]
    refine prod_le_prod (by intros; norm_num) fun p h => ?_
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
    rw [← one_div]
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) h2]
  let L := 3*4^s.card
  have hL : (L : ℝ) * density s > 2 * (2 : ℝ)^s.card := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg L))
    unfold L
    push_cast
    rw [mul_assoc,← mul_pow, show (4 : ℝ) * (1/2) = 2 by norm_num]
    gcongr; norm_num
  have hdiff : count s (n+L) ≠ count s n := by
    have h₁ := (abs_le.mp (count_error s hp n)).2
    have h₂ := (abs_le.mp (count_error s hp (n+L))).1
    rw [Nat.cast_add] at h₂
    intro h
    linarith
  by_contra! ha
  apply hdiff
  unfold count
  rw [sum_range_add]
  suffices (∑ x ∈ range L, ∏ p ∈ s, (1 + if p ∣ n+x+1 then (-1 : ℝ) else 0)) = 0 by
    rw [this,add_zero]
  refine sum_eq_zero fun x hx => ?_
  have hnc := ha (n+x+1) (by omega) (by change _ ≤ n+L; have := mem_range.mp hx; omega)
  by_contra hprod
  apply hnc
  refine Nat.coprime_of_dvd fun p hprime hpu hpK => hprod ?_
  refine prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hprime,hpK,hK.ne'⟩) ?_
  simp [hpu]



/-- A polynomial bound on K gives a uniform square-root bound on the length
of the sieve interval. The cutoff depends only on the degree. -/
theorem interval_sq {K n k : ℕ} (hK : 0 < K) (hk : 0 < k) (hpoly : K ≤ n ^ k) :
    (3*4^K.primeFactors.card)^2 ≤ 9 * 16^(16^k) * n := by
  let s := K.primeFactors
  let B : ℕ := 16^k
  have hb : 0 < B := by unfold B; positivity
  have hs : B^s.card ≤ B^B * K := by
    let t := s.filter (· < B)
    have ht : t ⊆ s := filter_subset _ _
    have hcard : t.card ≤ B := by
      rw [← card_range B]
      exact card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
    rw [← card_sdiff_add_card_eq_card ht,add_comm,pow_add]
    refine Nat.mul_le_mul (Nat.pow_le_pow_right hb hcard) ?_
    rw [← prod_const]
    refine le_trans (b := ∏ p ∈ s \ t, p) (prod_le_prod (by intros; omega) ?_) ?_
    · intro p h
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
      exact le_of_not_gt fun hlt => h₂ (mem_filter.mpr ⟨h₁,hlt⟩)
    · apply Nat.le_of_dvd hK
      exact (prod_dvd_prod_of_subset _ _ _ sdiff_subset).trans (Nat.prod_primeFactors_dvd K)
  have he : 16^s.card ≤ 16^B * n := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hk.ne').mp
    rw [mul_pow,pow_right_comm (16:ℕ) B k,pow_right_comm (16:ℕ) s.card k]
    exact hs.trans (Nat.mul_le_mul_left _ hpoly)
  rw [mul_pow,pow_right_comm (4:ℕ),mul_assoc]
  exact Nat.mul_le_mul_left 9 he

end SynchronousBinary.Tsirelson.Word.Sieve
