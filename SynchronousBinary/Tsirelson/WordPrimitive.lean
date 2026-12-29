import SynchronousBinary.Tsirelson.WordTranslate

/-! Uniform step size for varying a coefficient of a unimodular pair while
keeping both output coordinates coprime to a prescribed modulus. -/
set_option autoImplicit false
namespace SynchronousBinary.Tsirelson.Word.Bracket
open Finset
variable {K u v w z k l : ℕ}

theorem difference (hK : 0 < K) (x y : ℕ) : ∃ a : ℕ, a+y ≡ x [MOD K] := by
  refine ⟨K*y+x-y,?_⟩
  rw [Nat.sub_add_cancel ((Nat.le_mul_of_pos_left y hK).trans (Nat.le_add_right _ _))]
  exact Nat.ModEq.modulus_mul_add

theorem one_residues (hd : u*z = v*w+1) (hk : k+w ≡ z [MOD K]) (hl : l+v ≡ u [MOD K]) :
    (k*u+l*w ≡ 1 [MOD K]) ∧ (k*v+l*z ≡ 1 [MOD K]) := by
  constructor
  · have hm := (hk.mul_right u).add (hl.mul_right w)
    rw [show (k+w)*u+(l+v)*w = k*u+l*w + (w*u+v*w) by ring,
        show z*u+u*w = 1+(w*u+v*w) by rw [mul_comm z u,hd]; ring] at hm
    exact hm.add_right_cancel' _
  · have hm := (hk.mul_right v).add (hl.mul_right z)
    rw [show (k+w)*v+(l+v)*z = k*v+l*z + (w*v+v*z) by ring,
        show z*v+u*z = 1+(w*v+v*z) by rw [hd]; ring] at hm
    exact hm.add_right_cancel' _

theorem preserve_coprime (hd : u*z = v*w+1) (hc : Nat.Coprime k l) :
    Nat.Coprime (k*u+l*w) (k*v+l*z) := by
  apply Nat.coprime_of_dvd
  intro p hp hx hy
  apply Nat.not_coprime_of_dvd_of_dvd hp.one_lt _ _ hc
  · rw [← Nat.dvd_add_right (dvd_mul_of_dvd_left hy w),
        show (k*v+l*z)*w+k = (k*u+l*w)*z by rw [add_mul (k*u),mul_assoc k u,hd]; ring]
    exact dvd_mul_of_dvd_left hx _
  · rw [← Nat.dvd_add_right (dvd_mul_of_dvd_left hx v),
        show (k*u+l*w)*v+l = (k*v+l*z)*u by rw [add_mul (k*v),mul_assoc l z,mul_comm z u,hd]; ring]
    exact dvd_mul_of_dvd_left hy _

private theorem avoid_extra (hl : 0 < l) (a : ℕ) :
    ∃ b : ℕ, b ≡ a [MOD K] ∧ ∀ p, Nat.Prime p → p ∣ l → ¬p ∣ K → ¬p ∣ b := by
  let s := l.primeFactors.filter (fun p => ¬p ∣ K)
  have hp : ∀ p ∈ s, Nat.Prime p := fun p h =>
    Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  let M := ∏ p ∈ s, p
  have hc : Nat.Coprime K M := Nat.Coprime.prod_right fun p h =>
    ((hp p h).coprime_iff_not_dvd.mpr (mem_filter.mp h).2).symm
  obtain ⟨b,hb,hm⟩ := Nat.chineseRemainder hc a 1
  refine ⟨b,hb,fun p hprim hpl hn hd => ?_⟩
  have hpm : p ∣ M := dvd_prod_of_mem id (mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hprim,hpl,hl.ne'⟩,hn⟩)
  exact hprim.ne_one (Nat.eq_one_of_dvd_one ((hm.dvd_iff hpm).mp hd))


theorem progression (hd : u*z = v*w+1) (hK : 0 < K) :
    ∃ l b : ℕ, 0 < l ∧ l ≤ 2*K ∧ b < K*l ∧
      ∀ t : ℕ, let k := b+t*(K*l)
               let x := k*u+l*w
               let y := k*v+l*z
               Nat.Coprime x y ∧ Nat.Coprime (x*y) K := by
  obtain ⟨a,ha⟩ := difference hK z w
  obtain ⟨c,hc⟩ := difference hK u v
  let l := K + c%K
  have hl : 0 < l := by unfold l; omega
  have hl' : l + v ≡ u [MOD K] := by
    have h : K+c%K ≡ c [MOD K] := by
      have hm := (dvd_refl K).modEq_zero_nat.add (Nat.mod_modEq c K)
      rwa [zero_add] at hm
    exact (h.add_right v).trans hc
  obtain ⟨d,hd₁,hd₂⟩ := avoid_extra (K := K) hl a
  let b := d%(K*l)
  refine ⟨l,b,hl,by unfold l; have := Nat.mod_lt c hK; omega,
    Nat.mod_lt d (by positivity),?_⟩
  intro t
  let k := b+t*(K*l)
  have hm : k ≡ d [MOD K*l] := by
    have h := (Nat.mod_modEq d (K*l)).add (dvd_mul_left (K*l) t).modEq_zero_nat
    rwa [add_zero] at h
  have hk := (((hm.of_dvd (dvd_mul_right K l)).trans hd₁).add_right w).trans ha
  obtain ⟨hx,hy⟩ := one_residues hd hk hl'
  have he (p : ℕ) (hp : Nat.Prime p) (hpk : p ∣ K) (hpx : p ∣ k*u+l*w) : False :=
    hp.ne_one (Nat.eq_one_of_dvd_one ((hx.dvd_iff hpk).mp hpx))
  constructor
  · apply preserve_coprime hd
    apply Nat.coprime_of_dvd
    intro p hp hpk hpl
    by_cases h : p ∣ K
    · exact he p hp h (dvd_add (dvd_mul_of_dvd_left hpk _) (dvd_mul_of_dvd_left hpl _))
    · exact hd₂ p hp hpl h ((hm.dvd_iff (dvd_mul_of_dvd_right hpl K)).mp hpk)
  · apply Nat.coprime_of_dvd
    intro p hp hdv hpk
    rcases hp.dvd_mul.mp hdv with h | h
    · exact he p hp hpk h
    · exact hp.ne_one (Nat.eq_one_of_dvd_one ((hy.dvd_iff hpk).mp h))

end SynchronousBinary.Tsirelson.Word.Bracket
