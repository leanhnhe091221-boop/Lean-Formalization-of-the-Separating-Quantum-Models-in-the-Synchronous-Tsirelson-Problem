import SynchronousBinary.Eight.Words.BinaryWordDefinitions
import Mathlib.Tactic

/-! Exact finite binary encoding: injectivity at a fixed length, the positional
bound, and the cyclic shift equation for the periodic-fraction numerator. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.BinaryWord

lemma numeral_cons (a : Bool) (w : List Bool) :
    numeral (a::w)=numeral w+a.toNat*2^w.length := by
  simp [numeral,List.reverse_cons,List.map_append,Nat.ofDigits_append,mul_comm]

lemma numeral_append (w : List Bool) (a : Bool) :
    numeral (w++[a])=2*numeral w+a.toNat := by
  simp [numeral,List.reverse_append,Nat.ofDigits_cons,add_comm]

theorem numeral_lt (w : List Bool) : numeral w<2^w.length := by
  have h := Nat.ofDigits_lt_base_pow_length (by decide : 1<2)
    (l := w.reverse.map Bool.toNat) (by
      intro n hn
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hn
      cases b <;> decide)
  simpa only [numeral,List.length_map,List.length_reverse] using h

theorem numeral_injective {v w : List Bool} (hlen : v.length=w.length)
    (heq : numeral v=numeral w) : v=w := by
  have hd (l : List Bool) : ∀ n ∈ l.reverse.map Bool.toNat, n<2 := by
    intro n hn
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hn
    cases b <;> decide
  have hl := Nat.ofDigits_inj_of_len_eq (by decide : 1<2)
    (by simpa only [List.length_map,List.length_reverse] using hlen) (hd v) (hd w) heq
  have hi : Function.Injective Bool.toNat := by intro a b h; cases a <;> cases b <;> simp_all
  exact List.reverse_injective (hi.list_map hl)

theorem primitive_numeral_injective {I : Type*} (k : ℕ) (δ : I ≃ I) (e : I → Bool)
    (hp : Primitive k δ e) : Function.Injective (fun i => numeral (orbitWord k δ e i)) := by
  intro i j h
  apply hp
  exact numeral_injective (by simp [orbitWord]) h

theorem orbit_numeral_recurrence {I : Type*} (k : ℕ) (δ : I ≃ I) (e : I → Bool) (i : I)
    (hperiod : (δ^(k+1)) i=i) :
    2*numeral (orbitWord (k+1) δ e i)=
      numeral (orbitWord (k+1) δ e (δ i))+(e i).toNat*(2^(k+1)-1) := by
  let t : List Bool := List.ofFn (fun n : Fin k => e ((δ^((n:ℕ)+1)) i))
  have hfirst : orbitWord (k+1) δ e i=e i::t := by
    simp only [orbitWord,List.ofFn_succ,pow_zero,Equiv.Perm.one_apply,Fin.val_succ]
    rfl
  have hnext : orbitWord (k+1) δ e (δ i)=t++[e i] := by
    rw [orbitWord,List.ofFn_succ']
    have hh (n : ℕ) : (δ^n) (δ i)=(δ^(n+1)) i := by
      rw [pow_succ,Equiv.Perm.mul_apply]
    simp only [Fin.val_castSucc,Fin.val_last,hh,hperiod]
    exact List.concat_eq_append
  rw [hfirst,hnext,numeral_cons,numeral_append]
  have ht : t.length=k := by simp [t]
  rw [ht,pow_succ]
  have hpow : 0<2^k := by positivity
  have hsub : 2^k*2-1+1=2^k*2 := Nat.sub_add_cancel (by omega)
  nlinarith

end SynchronousBinary.BinaryWord
