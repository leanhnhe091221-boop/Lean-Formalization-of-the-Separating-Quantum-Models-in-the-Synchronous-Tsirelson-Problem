import SynchronousBinary.Tsirelson.WordProgression
import Mathlib.Data.Nat.Factorization.Basic

/-! Primitive lattice points on an integral level of a two-letter cost (Lemma 10.2). -/
set_option autoImplicit false
namespace SynchronousBinary.Tsirelson.Word
open Finset

namespace Translate
variable {A B x y k K p : ℕ}

theorem seed (hAB : Nat.Coprime A B) (hA : 0 < A) (hB : 0 < B) (k : ℕ) :
    ∃ x y : ℕ, A*x = B*y + k := by
  obtain ⟨n,ha,hb⟩ := Nat.chineseRemainder hAB 0 k
  obtain ⟨x,hx⟩ := Nat.modEq_zero_iff_dvd.mp ha
  let u := n + k*(A*B)
  have hu : k ≤ u := le_trans (Nat.le_mul_of_pos_right k (Nat.mul_pos hA hB)) (Nat.le_add_left _ _)
  have hm : u ≡ k [MOD B] := by
    apply Nat.ModEq.trans _ hb
    simpa only [add_zero] using (dvd_mul_of_dvd_right (dvd_mul_left B A) k).modEq_zero_nat.add_left n
  obtain ⟨y,hy⟩ := (Nat.modEq_iff_dvd' hu).mp hm.symm
  refine ⟨x+k*B,y,?_⟩
  rw [← hy,Nat.sub_add_cancel hu]
  unfold u
  rw [hx]; ring

theorem avoid (x : ℕ) (hb : ¬ p ∣ B) : ∃ r : ℕ, ¬ p ∣ x+r*B := by
  by_cases hx : p ∣ x
  · exact ⟨1, by simpa using (mt (Nat.dvd_add_right hx).mp hb : ¬ p ∣ x+B)⟩
  · exact ⟨0, by simpa⟩

theorem avoid_two (x y : ℕ) (hp : Nat.Prime p) (h : 2 < p)
    (ha : ¬ p ∣ A) (hb : ¬ p ∣ B) :
    ∃ r : ℕ, (¬ p ∣ x+r*B) ∧ (¬ p ∣ y+r*A) := by
  let F : Bool → ℕ := fun b => if b then x else y
  let S : Bool → ℕ := fun b => if b then B else A
  have hs (b : Bool) : Nat.Coprime p (S b) := by
    apply hp.coprime_iff_not_dvd.mpr
    cases b <;> assumption
  by_contra! hn
  have ht (t : Fin p) : ∃ b : Bool, p ∣ F b + t.val * S b := by
    by_cases h : p ∣ x + t.val * B
    · exact ⟨true,h⟩
    · exact ⟨false,hn _ h⟩
  choose f hf using ht
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa)
  have hu := hf u
  rw [he] at hu
  have hm := hu.modEq_zero_nat.trans (hf v).modEq_zero_nat.symm
  have hr := Nat.ModEq.cancel_right_of_coprime (hs _) (hm.add_left_cancel' _)
  exact huv (Fin.ext (hr.eq_of_lt_of_lt u.isLt v.isLt))

theorem local_shift (hAB : Nat.Coprime A B) (he : A*x = B*y+k)
    (hk : ∀ q, Nat.Prime q → q ∣ K → q ∣ A*B → ¬q ∣ k)
    (hpar : 2 ∣ K → k ≡ A+B [MOD 2]) (hp : Nat.Prime p) :
    ∃ t : ℕ, (¬p ∣ x+t*B ∨ ¬p ∣ y+t*A) ∧
      (p ∣ K → (¬p ∣ x+t*B) ∧ (¬p ∣ y+t*A)) := by
  have ht (t : ℕ) : A*(x+t*B) = B*(y+t*A)+k := by
    rw [mul_add,he]; ring
  by_cases ha : p ∣ A
  · have hb : ¬p ∣ B := fun hd => Nat.not_coprime_of_dvd_of_dvd hp.one_lt ha hd hAB
    obtain ⟨t,hx⟩ := avoid x hb
    refine ⟨t,.inl hx,fun hK => ⟨hx,fun hy => ?_⟩⟩
    apply hk p hp hK (dvd_mul_of_dvd_left ha _)
    rw [← Nat.dvd_add_right (dvd_mul_of_dvd_right hy B), ← ht]
    exact dvd_mul_of_dvd_left ha _
  by_cases hb : p ∣ B
  · obtain ⟨t,hy⟩ := avoid y ha
    refine ⟨t,.inr hy,fun hK => ⟨fun hx => ?_,hy⟩⟩
    apply hk p hp hK (dvd_mul_of_dvd_right hb _)
    rw [← Nat.dvd_add_right (dvd_mul_of_dvd_left hb (y+t*A)),← ht]
    exact dvd_mul_of_dvd_right hx _
  by_cases h2 : p = 2
  · subst p
    obtain ⟨t,hx⟩ := avoid x hb
    refine ⟨t,.inl hx,fun hK => ⟨hx,fun hy => ?_⟩⟩
    have hmod := hpar hK
    unfold Nat.ModEq at hmod
    have hk2 : 2 ∣ k := by omega
    have hd : 2 ∣ A * (x+t*B) := (ht t).symm ▸ dvd_add (dvd_mul_of_dvd_right hy _) hk2
    exact (hp.dvd_mul.mp hd).elim ha hx
  obtain ⟨t,ht'⟩ := avoid_two x y hp (by have := hp.two_le; omega) ha hb
  exact ⟨t,.inl ht'.1,fun _ => ht'⟩

/-- A single translation realizes both coprimality conditions simultaneously.
The parameter R is arbitrary, so either coordinate can be made as large as needed. -/
theorem primitive (hA : 0 < A) (hB : 0 < B) (hAB : Nat.Coprime A B) (hk : 0 < k)
    (hK : 0 < K) (havoid : ∀ q, Nat.Prime q → q ∣ K → q ∣ A*B → ¬ q ∣ k)
    (hpar : 2 ∣ K → k ≡ A+B [MOD 2]) (R : ℕ) :
    ∃ x y : ℕ, R < x ∧ R < y ∧ x.Coprime y ∧ (x*y).Coprime K ∧ A*x = B*y + k := by
  obtain ⟨x,y,he⟩ := seed hAB hA hB k
  let s := (k*K).primeFactors
  have hp : ∀ p ∈ s, Nat.Prime p := fun p h => Nat.prime_of_mem_primeFactors h
  have hr (p : ℕ) : ∃ t : ℕ, p ∈ s → (¬p ∣ x+t*B ∨ ¬p ∣ y+t*A) ∧
      (p ∣ K → (¬p ∣ x+t*B) ∧ (¬p ∣ y+t*A)) := by
    by_cases h : p ∈ s
    · obtain ⟨t,ht⟩ := local_shift hAB he havoid hpar (hp p h)
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose r hr using hr
  obtain ⟨n,hn⟩ := Nat.chineseRemainderOfFinset r id s
    (fun p h => (hp p h).ne_zero) (fun p h q h' ne =>
      (Nat.coprime_primes (hp p h) (hp q h')).mpr ne)
  let M := ∏ q ∈ s, q
  let t := n + (R+1)*M
  have ht : R < t := le_trans (Nat.le_mul_of_pos_right (R+1)
    (show 0 < M from prod_pos (fun p h => (hp p h).pos))) (Nat.le_add_left _ _)
  have hm (p : ℕ) (h : p ∈ s) (u v : ℕ) : p ∣ u+t*v ↔ p ∣ u+r p*v := by
    have hd : p ∣ M := dvd_prod_of_mem id h
    have he : t ≡ r p [MOD p] := by
      apply Nat.ModEq.trans _ (hn p h)
      have ha := (dvd_mul_of_dvd_right hd (R+1)).modEq_zero_nat.add_left n
      rw [add_zero] at ha; exact ha
    exact ((he.mul_right v).add_left u).dvd_iff (dvd_refl p)
  have he' : A*(x+t*B) = B*(y+t*A)+k := by rw [mul_add,he]; ring
  refine ⟨x+t*B,y+t*A,lt_of_lt_of_le ht ((Nat.le_mul_of_pos_right t hB).trans
    (Nat.le_add_left _ _)),lt_of_lt_of_le ht ((Nat.le_mul_of_pos_right t hA).trans
    (Nat.le_add_left _ _)),?_,?_,he'⟩
  · apply Nat.coprime_of_dvd
    intro p hp hx hy
    have hd : p ∣ k := by
      rw [← Nat.dvd_add_right (dvd_mul_of_dvd_right hy B),← he']
      exact dvd_mul_of_dvd_right hx _
    have h : p ∈ s := Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_of_dvd_left hd _,by positivity⟩
    exact (hr p h).1.elim (fun h' => h' ((hm p h x B).mp hx))
      (fun h' => h' ((hm p h y A).mp hy))
  · apply Nat.coprime_of_dvd
    intro p hp hd hKp
    have h : p ∈ s := Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_of_dvd_right hKp _,by positivity⟩
    obtain ⟨hx,hy⟩ := (hr p h).2 hKp
    exact (hp.dvd_mul.mp hd).elim (fun h' => hx ((hm p h x B).mp h'))
      (fun h' => hy ((hm p h y A).mp h'))

end Translate
end SynchronousBinary.Tsirelson.Word
