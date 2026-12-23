import SynchronousBinary.Six.Analysis.SixPrescribedReciprocal
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Eval.Irreducible

/-! Lift both ends to +1 and each interior bit to 0 or -1. The resulting
integral polynomial is reciprocal and irreducible over both ℤ and ℚ. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word
open Polynomial Finset
open scoped Polynomial Classical

def marks (q : Poly) := q.support.erase 0 |>.erase q.natDegree
def binary (s : Finset ℕ) : ℤ[X] := ∑ i∈s,X^i
lemma binary_coeff (s : Finset ℕ) (i : ℕ) : (binary s).coeff i=if i∈s then 1 else 0 := by
  simp [binary,finsetSum_coeff,coeff_X_pow,Finset.sum_ite_eq]
lemma binary_degree (s : Finset ℕ) {D : ℕ} (h : ∀ i∈s,i≤D) : (binary s).natDegree≤D := natDegree_sum_le_of_forall_le _ _ (fun i hi=>by rw [natDegree_X_pow]; exact h i hi)

def signedWord (D : ℕ) (s : Finset ℕ) : ℤ[X] := 1+X^D-binary s
lemma signed_coeff (D : ℕ) (s : Finset ℕ) (k : ℕ) : (signedWord D s).coeff k=(if k=0 then 1 else 0)+(if k=D then 1 else 0)-(if k∈s then 1 else 0) := by simp [signedWord,coeff_add,coeff_X_pow,binary_coeff,coeff_one]

/-- Endpoint convention, support symmetry, and irreducibility are supplied by
a single choice, for an arbitrary prescribed mask on [1,l]. -/
theorem integer_mask (l N : ℕ) (v : Fin l → Bool) : ∃ n : ℕ, N<n ∧ l<2*n ∧ ∃ s : Finset ℕ,
    (∀ i : ℕ, i ∈ s → 0 < i ∧ i < 2*n) ∧ (∀ k : ℕ, k ≤ 2*n → (k ∈ s ↔ 2*n-k ∈ s)) ∧ (∀ i : Fin l,i.val+1∈s ↔ v i=true) ∧
    let f := signedWord (2*n) s; f.Monic ∧ f.natDegree=2*n ∧ f.reverse=f ∧ Irreducible f ∧ Irreducible (f.map (Int.castRingHom ℚ)) ∧ Irreducible (f.map (Int.castRingHom Bit)) := by
  let w (i : Fin l) : Bit := if v i then 1 else 0
  obtain ⟨n,large,q,qm,deg,rev,prime,c0,c⟩ := reciprocal_prime l (max N l) w
  let D := 2*n; have dn : 0<D := by dsimp [D]; omega
  let s := marks q
  have sm (k : ℕ) : k∈s ↔ k≠D ∧ k≠0 ∧ q.coeff k≠0 := by simp [s,marks,deg,D,Polynomial.mem_support_iff]
  have sym (k : ℕ) (h : k≤D) : q.coeff (D-k)=q.coeff k := by simpa only [coeff_reverse,show q.natDegree=D from deg,revAt_le h] using congrArg (fun p : Poly=>p.coeff k) rev
  have inner (k) (h : k∈s) : 0<k ∧ k<D := by obtain ⟨ne,nz,hc⟩ := (sm k).mp h; have le := le_natDegree_of_ne_zero hc; rw [deg] at le; exact ⟨Nat.pos_of_ne_zero nz,lt_of_le_of_ne le ne⟩
  have sym' (k : ℕ) (h : k≤D) : k∈s ↔ D-k∈s := by rw [sm k,sm (D-k),sym k h]; by_cases nz : q.coeff k=0 <;> simp only [nz,ne_eq,not_true_eq_false,and_false,not_false_eq_true,and_true,and_self] <;> omega
  refine ⟨n,by omega,by dsimp [D] at dn; omega,s,inner,sym',?_,?_⟩
  · intro i; rw [sm,c]; dsimp only [w]; cases v i <;> simp <;> dsimp only [D] <;> omega
  let f := signedWord D s
  have niz : D∉s := fun h=>(inner D h).2.false; have zero : 0∉s := fun h=>(inner 0 h).1.false
  have ec : f.coeff D=1 := by rw [show f=signedWord D s from rfl,signed_coeff,if_neg dn.ne',if_pos rfl,if_neg niz]; norm_num
  have dl : f.natDegree≤D := by
    change (1+X^D-binary s).natDegree≤D; apply (natDegree_sub_le _ _).trans; apply max_le
    · apply (natDegree_add_le _ _).trans; apply max_le <;> simp
    · exact binary_degree s (fun k hk=>(inner k hk).2.le)
  have d : f.natDegree=D := le_antisymm dl (le_natDegree_of_ne_zero (ec ▸ one_ne_zero))
  have fm : f.Monic := by change f.coeff f.natDegree=1; rw [d,ec]
  have fr : f.reverse=f := by
    ext k; rw [coeff_reverse,d]; by_cases h : k≤D
    · rw [revAt_le h]; simp only [f,signed_coeff,←sym' k h,show D-k=D ↔ k=0 by omega,show D-k=0 ↔ k=D by omega]; ring
    · rw [revAt_eq_self_of_lt (lt_of_not_ge h)]
  have mod2 : f.map (Int.castRingHom Bit)=q := by
    ext k; rw [coeff_map,show f=signedWord D s from rfl,signed_coeff]; by_cases h : k=0
    · subst k; simp [Ne.symm dn.ne',zero,c0]
    by_cases hd : k=D
    · subst k; rw [show q.coeff D=1 from (show q.natDegree=D from deg) ▸ qm.coeff_natDegree]; simp [dn.ne',niz]
    · rw [if_neg h,if_neg hd,zero_add]; by_cases hc : q.coeff k=0
      · rw [if_neg (fun mem=>(sm k).mp mem |>.2.2 hc),hc]; simp
      · rw [if_pos ((sm k).mpr ⟨hd,h,hc⟩),show q.coeff k=1 from (by decide : ∀ t : Bit,t≠0 → t=1) _ hc]; decide
  have fi : Irreducible f := Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom Bit) f fm (mod2 ▸ prime)
  exact ⟨fm,d,fr,fi,(IsPrimitive.Int.irreducible_iff_irreducible_map_cast fm.isPrimitive).mp fi,mod2 ▸ prime⟩

/-- The prescribed positive end mask of the manuscript; it is reflected at the
other end by the preceding theorem. -/
def mask (b k : ℕ) : Prop := (b/2≤k ∧ k≤3*b/4 ∧ Even k) ∨ (b≤k ∧ k≤2*b) ∨ k=4*b ∨ k=7*b

theorem clock_polynomial (b N : ℕ) : ∃ n : ℕ,max N (10*b)<n ∧ ∃ s : Finset ℕ,
    (∀ i : ℕ, i ∈ s → 0 < i ∧ i < 2*n) ∧ (∀ k : ℕ, k ≤ 2*n → (k ∈ s ↔ 2*n-k ∈ s)) ∧ (∀ k,0 < k → k≤8*b → (k∈s ↔ mask b k)) ∧
    let f := signedWord (2*n) s; f.Monic ∧ f.natDegree=2*n ∧ f.reverse=f ∧ Irreducible f ∧ Irreducible (f.map (Int.castRingHom ℚ)) ∧ Irreducible (f.map (Int.castRingHom Bit)) := by
  let v (i : Fin (8*b)) := decide (mask b (i.val+1))
  obtain ⟨n,hn,_,s,hs,sy,p,h⟩ := integer_mask (8*b) (max N (10*b)) v
  refine ⟨n,hn,s,hs,sy,?_,h⟩; intro k hk le; obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simpa only [v,decide_eq_true_eq] using p ⟨i,by omega⟩

end SynchronousBinary.Six.Word
