import SynchronousBinary.Tsirelson.WordPrimitive
import SynchronousBinary.Tsirelson.WordBracket
import SynchronousBinary.Tsirelson.WordSieve

/-! Two independent scalar grids in Lemma 10.2. The first pair of lengths
is constrained modulo a polynomial-size modulus. The second pair only
requires its two rational slopes to be units at the forbidden primes. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Finset

def PairApprox (α β T ε : ℝ) (K R : ℕ) : Prop :=
  ∃ x y : ℕ, R < x ∧ R < y ∧ Nat.Coprime x y ∧ Nat.Coprime (x*y) K ∧
    |α*x - β*y - T| ≤ ε

namespace PairApprox
variable {α β T ε δ : ℝ} {A B K R : ℕ}

theorem swap (h : PairApprox β α (-T) ε K R) : PairApprox α β T ε K R := by
  obtain ⟨x,y,hx,hy,hc,hK,he⟩ := h
  refine ⟨y,x,hy,hx,hc.symm,by rwa [mul_comm],?_⟩
  rwa [show α*y - β*x - T = -(β*x - α*y - -T) by ring, abs_neg]

theorem mono (h : PairApprox α β T ε K R) (he : ε ≤ δ) : PairApprox α β T δ K R := by
  obtain ⟨x,y,hx,hy,hc,hK,ha⟩ := h
  exact ⟨x,y,hx,hy,hc,hK,ha.trans he⟩

private lemma progress (d a b : ℝ) (hd : 0 < d) (ha : 0 ≤ a) (hab : a < d)
    (hb : 0 ≤ b) (hT : 0 ≤ T) (R : ℕ) :
    ∃ t : ℕ, R < t ∧ |a + t*d - b - T| ≤ (R+2)*d + b := by
  let q := ⌊T/d⌋₊
  have h₁ : (q:ℝ)*d ≤ T := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have h₂ : T < ((q:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  refine ⟨q+R+1,by omega,?_⟩
  push_cast
  rw [abs_le]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) R]

private theorem positive (hα : 0 < α) (hβ : 0 < β) (h : Irrational (α/β))
    (hK : 0 < K) (hT : 0 ≤ T) (hε : 0 < ε) : PairApprox α β T ε K R := by
  let c : ℝ := (R+2 : ℝ) * ((K : ℝ) * (2*K)) + 2*K
  have hc : 0 < c := by unfold c; positivity
  let e := min α (ε/c)
  have he : 0 < e := lt_min hα (by positivity)
  obtain ⟨u,v,w,z,hd,h₁,h₂,h₃,h₄⟩ := Bracket.small hα hβ h he
  have hu : 0 < u := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hd)
  have hv : 0 < v := by
    by_contra! hv'
    have hαu := mul_le_mul_of_nonneg_left
      (show (1:ℝ) ≤ ↑u by exact_mod_cast hu) hα.le
    rw [Nat.eq_zero_of_le_zero hv',Nat.cast_zero,mul_zero,sub_zero] at h₂
    linarith [h₂.trans_le (min_le_left _ _)]
  obtain ⟨l,b,hl,hl',hb,hpair⟩ := Bracket.progression hd hK
  let d := (↑(K*l : ℕ) : ℝ)*(α*u - β*v)
  have hm : 0 < K*l := Nat.mul_pos hK hl
  have hbd : (b:ℝ)*(α*u - β*v) < d := mul_lt_mul_of_pos_right (by exact_mod_cast hb) h₁
  obtain ⟨t,ht,ht'⟩ := progress d _ ((l:ℝ)*(β*z - α*w)) (by unfold d; positivity)
    (by positivity) hbd (by positivity) hT R
  let k := b+t*(K*l)
  have htk : R < k := ht.trans_le ((Nat.le_mul_of_pos_right t hm).trans (Nat.le_add_left _ _))
  refine ⟨k*u+l*w,k*v+l*z,htk.trans_le ((Nat.le_mul_of_pos_right k hu).trans
    (Nat.le_add_right _ _)),htk.trans_le ((Nat.le_mul_of_pos_right k hv).trans
    (Nat.le_add_right _ _)),(hpair t).1,(hpair t).2,?_⟩
  rw [show α*↑(k*u+l*w : ℕ) - β*↑(k*v+l*z : ℕ) =
      (b:ℝ)*(α*u - β*v) + t*d - (l:ℝ)*(β*z - α*w) by
        unfold k d; push_cast; ring]
  apply ht'.trans
  apply le_trans (b := c*e)
  · unfold c d
    rw [add_mul _ _ e,mul_assoc _ _ e,Nat.cast_mul]
    have hlr : (l:ℝ) ≤ 2*K := by exact_mod_cast hl'
    gcongr
  · rw [mul_comm]
    exact (le_div_iff₀ hc).mp (min_le_right _ _)

theorem irrational (hα : 0 < α) (hβ : 0 < β) (h : Irrational (α/β))
    (hK : 0 < K) (hε : 0 < ε) : PairApprox α β T ε K R := by
  rcases le_total 0 T with hT|hT
  · exact positive hα hβ h hK hT hε
  · exact swap (positive hβ hα (by simpa using h.inv) hK (neg_nonneg.mpr hT) hε)


private lemma rational_level (hA : 0 < A) (hB : 0 < B) (hc : Nat.Coprime A B)
    (hK : 0 < K) {k : ℕ} (hk : 0 < k)
    (havoid : ∀ q, Nat.Prime q → q ∣ K → q ∣ A*B → ¬ q ∣ k)
    (hpar : 2 ∣ K → k ≡ A+B [MOD 2]) (he : |k*δ - T| ≤ ε) :
    PairApprox (A*δ) (B*δ) T ε K R := by
  obtain ⟨x,y,hx,hy,hxy,hK',he'⟩ := Translate.primitive hA hB hc hk hK havoid hpar R
  have he'' : (A:ℝ)*x = B*y+k := by exact_mod_cast he'
  exact ⟨x,y,hx,hy,hxy,hK',by
    rwa [show (A*δ)*x - (B*δ)*y = k*δ by rw [mul_right_comm _ δ, he'']; ring]⟩

private lemma grid_error (hT : 0 ≤ T) (hδ : 0 < δ) {j u L : ℕ} (hj : 0 < j)
    (hu : ⌊T / (j*δ)⌋₊ < u) (hu' : u ≤ ⌊T / (j*δ)⌋₊ + L) :
    |↑(j*u : ℕ)*δ - T| ≤ L*(j*δ) := by
  have hd : 0 < j*δ := by positivity
  have h₁ := (le_div_iff₀ hd).mp (Nat.floor_le (show 0 ≤ T/(j*δ) by positivity))
  have h₂ := (div_lt_iff₀ hd).mp ((Nat.lt_floor_add_one _).trans_le
    (show (↑⌊T/(j*δ)⌋₊:ℝ)+1 ≤ u by exact_mod_cast hu))
  have h₃ := mul_le_mul_of_nonneg_right
    (show (u:ℝ) ≤ ↑⌊T/(j*δ)⌋₊ + (L:ℝ) by exact_mod_cast hu') hd.le
  rw [Nat.cast_mul,abs_of_pos (by linarith)]
  linarith

def grid (K : ℕ) : ℕ := 3*4^(2*K).primeFactors.card

private theorem rational_first_pos (hA : 0 < A) (hB : 0 < B) (hc : Nat.Coprime A B)
    (hK : 0 < K) (hδ : 0 < δ) (hT : 0 ≤ T) :
    PairApprox (A*δ) (B*δ) T (grid K*(2*δ)) K R := by
  let j : ℕ := if 2 ∣ A+B then 2 else 1
  have hj : 0 < j := by unfold j; split <;> decide
  obtain ⟨u,hu,hu',hc'⟩ := Sieve.exists_coprime (2*K) ⌊T/(j*δ)⌋₊ (by positivity)
  have hodd : ¬ 2 ∣ u := fun h =>
    Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) h (dvd_mul_right _ K) hc'
  refine rational_level hA hB hc hK (k := j*u) (Nat.mul_pos hj (Nat.zero_lt_of_lt hu)) ?_ ?_ ?_
  · intro q hp hq hAB h
    rcases hp.dvd_mul.mp h with hd | hd
    · have h₂ : q ∣ 2 := hd.trans (by unfold j; split <;> decide)
      have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h₂
      subst q
      have hpar : 2 ∣ A+B := by unfold j at hd; split at hd <;> omega
      rcases Nat.prime_two.dvd_mul.mp hAB with ha|hb <;>
        exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (by omega) (by omega) hc
    · exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd (dvd_mul_of_dvd_right hq 2) hc'
  · intro _
    unfold Nat.ModEq j
    split <;> omega
  · apply (grid_error hT hδ hj hu hu').trans
    have hj' : (j:ℝ) ≤ 2 := by unfold j; split <;> norm_num
    change (grid K:ℝ)*(j*δ) ≤ _
    gcongr


theorem first (hA : 0 < A) (hB : 0 < B) (hc : Nat.Coprime A B)
    (hK : 0 < K) (hδ : 0 < δ) :
    PairApprox (A*δ) (B*δ) T (grid K*(2*δ)) K R := by
  rcases le_total 0 T with hT|hT
  · exact rational_first_pos hA hB hc hK hδ hT
  · exact swap (rational_first_pos hB hA hc.symm hK hδ (neg_nonneg.mpr hT))

private theorem second_pos (hA : 0 < A) (hB : 0 < B) (hc : Nat.Coprime A B)
    (hK : 0 < K) (hδ : 0 < δ) (havoid : Nat.Coprime K (2*(A*B))) (hT : 0 ≤ T) :
    PairApprox (A*δ) (B*δ) T δ K R := by
  let u := ⌊T/(1*δ)⌋₊ + 1
  refine rational_level hA hB hc hK (k := 1*u) (by unfold u; positivity) ?_ ?_ ?_
  · intro q hp hq hd _
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hq (dvd_mul_of_dvd_right hd 2) havoid
  · intro h₂
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) h₂
      (dvd_mul_right _ _) havoid).elim
  · have h := grid_error (j := 1) (L := 1) (u := u) hT hδ (by decide)
      (by simp [u]) (by simp [u])
    simpa using h

theorem second (hA : 0 < A) (hB : 0 < B) (hc : Nat.Coprime A B)
    (hK : 0 < K) (hδ : 0 < δ) (havoid : Nat.Coprime K (2*(A*B))) :
    PairApprox (A*δ) (B*δ) T δ K R := by
  rcases le_total 0 T with hT|hT
  · exact second_pos hA hB hc hK hδ havoid hT
  · exact swap (second_pos hB hA hc.symm hK hδ (by rwa [mul_comm B A]) (neg_nonneg.mpr hT))

end PairApprox
end SynchronousBinary.Tsirelson.Word
