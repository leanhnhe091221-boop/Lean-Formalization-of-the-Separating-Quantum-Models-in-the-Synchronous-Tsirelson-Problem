import SynchronousBinary.Six.Geometry.SixRootDecoder

/-! Chronological level and digit profiles, including the seam at exponent
zero. These are statements about all complete walks extracted from an actual
matrix graph, not about a simultaneous scalarization of operator products. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word
open Finset Flow
open scoped Classical

def position (K a n : ℕ) := if n<a then a-1-n else K+a-1-n
lemma position_lt {K a n : ℕ} (ak : a≤K) (nk : n<K) : position K a n<K := by unfold position; split_ifs <;> omega
lemma position_bit {K a n : ℕ} {s : Finset ℕ} (ak : a≤K) (nk : n<K) (sub : s⊆range K) :
    K-1-n∈spin K a s ↔ position K a n∈s := by
  have e : turn K a (position K a n)=K-1-n := by dsimp [turn,position]; split_ifs <;> omega
  rw [←e]; exact turn_mem sub ak (position_lt ak nk)

lemma walk_profile {A : Type*} [CStarAlgebra A] {K a : ℕ} {γ M : ℝ} (ak : a≤K) (kp : 0<K) (nz : γ≠0) (mp : M≠0)
    (C : Chain A K γ M⁻¹) {f : ℕ → ℝ} (path : C.Legal f) {b : Finset ℕ} (sub : b⊆range K) (id : C.bits f=spin K a b) (y : ℝ)
    (close : backwards b γ y K=y) (root : backwards b γ y a=M) :
    ∀ n<K, f n=M⁻¹*backwards b γ y (position K a n+1) ∧ (Chain.readBit γ M⁻¹ (f n) (f (n+1))=if position K a n∈b then 1 else 0) := by
  let Y := backwards b γ y; let level (n : ℕ) := Y (if n≤a then a-n else K+a-n)
  have digit (n) (nk : n<K) : (Chain.readBit γ M⁻¹ (f n) (f (n+1))=if position K a n∈b then 1 else 0) := by rw [←C.bit_at nk,id]; simp only [position_bit ak nk sub]
  have init := C.endpoint 0 (C.occupied_at path kp (Nat.zero_le _)) C.start
  have trace (n) (nk : n≤K) : M*f n=level n := by
    induction n with
    | zero => simpa only [level,if_pos (Nat.zero_le _),Nat.sub_zero,init,mul_one] using root.symm
    | succ n ih =>
      have h := congrArg (M*·) (C.path_step path (by omega : n<K) (inv_ne_zero mp)); change M*f (n+1)=M*(γ*f n-M⁻¹*_) at h
      rw [mul_sub,mul_left_comm M γ,←mul_assoc M M⁻¹,mul_inv_cancel₀ mp,one_mul,ih (by omega),digit _ (by omega)] at h
      let j := position K a n; have e := backwards_step b nz y j; change Y j=γ*Y (j+1)-_ at e
      have before : level n=Y (j+1) := by
        dsimp only [level,j,position]; by_cases l : n<a
        · rw [if_pos l.le,if_pos l,show a-1-n+1=a-n by omega]
        · rw [if_neg l]; by_cases eq : n=a
          · subst n; rw [if_pos le_rfl,Nat.sub_self,show K+a-1-a+1=K by omega,show Y 0=y from backwards_zero ..,show Y K=y from close]
          · rw [if_neg (by omega),show K+a-1-n+1=K+a-n by omega]
      have after : level (n+1)=Y j := by dsimp only [level,j,position]; split_ifs <;> congr 1 <;> omega
      rw [before] at h; rw [after,e]; exact h
  intro n nk; refine ⟨?_,digit n nk⟩
  have e := trace n nk.le
  have before : level n=Y (position K a n+1) := by
    dsimp only [level,position]; by_cases l : n<a
    · rw [if_pos l.le,if_pos l,show a-1-n+1=a-n by omega]
    · rw [if_neg l]; by_cases v : n=a
      · subst n; rw [if_pos le_rfl,Nat.sub_self,show K+a-1-a+1=K by omega,show Y 0=y from backwards_zero ..,show Y K=y from close]
      · rw [if_neg (by omega),show K+a-1-n+1=K+a-n by omega]
  change f n=M⁻¹*Y _; rw [←before,←e,←mul_assoc,inv_mul_cancel₀ mp,one_mul]

/-- Prefixes at a general (not necessarily round-aligned) cut separate by
lanes; their truncations have a different carry on either side of the cut. -/
lemma partial_packet (s : Fin 8 → Finset ℕ) (z : ℝ) (n : ℕ) : prefixValue (pack s) z n=∑ i : Fin 8,z^i.val*prefixValue (s i) (z^8) ((n+7-i.val)/8) := by
  let A (i : Fin 8) := s i∩range ((n+7-i.val)/8)
  have cut : pack s∩range n=pack A := by
    ext j; let i : Fin 8 := ⟨j%8,Nat.mod_lt _ (by decide)⟩; let r := j/8; have id : 8*r+i.val=j := by dsimp only [i,r]; omega
    have l := packed_bit s i r; have b := packed_bit A i r; rw [id] at l b
    rw [b,mem_inter,l,mem_range]; change (_ ∧ _) ↔ _∈_∩_; rw [mem_inter,mem_range,show (r<(n+7-i.val)/8) ↔ j<n by omega]
  rw [prefixValue,cut,packed_value]; rfl

/-- At each site the level *and* the digit depend on the same one of the two
labels. This also covers the periodic return, through `walk_profile`. -/
theorem one_side {I J : Type*} (R : J → Finset ℕ) (L : I → Finset ℕ) (pulse mask : Finset ℕ) (c p : ℕ) (z y : ℝ)
    (early : ∀ j,R j⊆range c) (late : ∀ i,∀ t∈L i,c≤t) (sameR : ∀ j j',packet (R j) (z^8)=packet (R j') (z^8)) (i i' : I) (j j' : J) :
    let s := fun i j=>eightRows (R j) (L i) pulse mask
    let Y := fun i j=>backwards (pack (s i j)) z y (p+1)
    let bit := fun i j=>p∈pack (s i j)
    (p<8*c → Y i j=Y i' j ∧ (bit i j ↔ bit i' j)) ∧ (8*c≤p → Y i j=Y i j' ∧ (bit i j ↔ bit i j')) := by
  let s := fun i j=>eightRows (R j) (L i) pulse mask
  let q : Fin 8 := ⟨p%8,Nat.mod_lt _ (by decide)⟩; let k := p/8
  have e : 8*k+q.val=p := by dsimp [k,q]; omega
  have md (i j) : p∈pack (s i j) ↔ k∈s i j q := by have h := packed_bit (s i j) q k; rwa [e] at h
  constructor
  · intro lo; refine ⟨?_,?_⟩
    · change backwards _ _ _ _=backwards _ _ _ _; rw [backwards,backwards,partial_packet,partial_packet]; congr 2; apply sum_congr rfl; intro t _; apply congrArg (_*·)
      by_cases eq : t=6
      · subst t; let d := (p+1+7-(6:Fin 8).val)/8; have dc : d≤c := by dsimp [d]; omega
        have empty (i) : L i∩range d=∅ := by apply eq_empty_iff_forall_notMem.mpr; intro x h; obtain ⟨l,t⟩ := mem_inter.mp h; have := late i x l; have := mem_range.mp t; omega
        change packet (L i∩range d) _=packet (L i'∩range d) _; rw [empty,empty]
      · simp only [eightRows,if_neg eq]
    · change _∈pack (s i j) ↔ _∈pack (s i' j); rw [md,md]; by_cases t : q=6
      · rw [t]; change k∈L i ↔ k∈L i'; have out (i) : k∉L i := fun h=>by have := late i k h; dsimp only [k] at *; omega
        exact iff_of_false (out i) (out i')
      · simp only [s,eightRows,if_neg t]
  · intro hi; refine ⟨?_,?_⟩
    · change backwards _ _ _ _=backwards _ _ _ _; rw [backwards,backwards,partial_packet,partial_packet]; congr 2; apply sum_congr rfl; intro t _; apply congrArg (_*·)
      by_cases eq : t=7
      · subst t; let d := (p+1+7-(7:Fin 8).val)/8; have cd : c≤d := by dsimp [d]; omega
        have all (j) : R j⊆range d := (early j).trans (range_mono cd)
        change packet (R j∩range d) _=packet (R j'∩range d) _; rw [inter_eq_left.mpr (all _),inter_eq_left.mpr (all _),sameR]
      · simp only [eightRows,if_neg eq]
    · change _∈pack (s i j) ↔ _∈pack (s i j'); rw [md,md]; by_cases t : q=7
      · rw [t]; change k∈R j ↔ k∈R j'; have out (j) : k∉R j := fun h=>by have := mem_range.mp (early j h); dsimp only [k] at *; omega
        exact iff_of_false (out j) (out j')
      · simp only [s,eightRows,if_neg t]
end SynchronousBinary.Six.Word
