import SynchronousBinary.Six.Geometry.SixRootProfiles

/-! At the end of a label-identification group the high part of the word
is one monomial. The full word values agree; deleting this monomial makes
the level at the checkpoint injective in the label, even for zero PVM labels. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
noncomputable section
namespace SynchronousBinary.Six.Word
open Polynomial Finset
open scoped Classical

namespace Layout
variable {r S : Finset ℕ} {h J D : ℕ} (L : Layout r S h J D)
include L
lemma right_high {i : ℕ} (hi : i∈S) : (allowed r S h J D i)\range D={D+i} := by
  ext k; rw [mem_sdiff,mem_range,mem_singleton]; constructor
  · rintro ⟨mem,ne⟩; let j := k-D; have cap := L.word_cap hi mem; have l : j≤J := by dsimp [j]; omega
    have k' : D+j=k := by dsimp [j]; omega
    have hm := ((L.end_slots hi j l).2).mp (k' ▸ mem); omega
  · rintro rfl; exact ⟨((L.end_slots hi i (L.labels i hi)).2).mpr rfl,by omega⟩
lemma left_high {i : ℕ} (hi : i∈S) (axis : ℕ) (big : D+J≤axis) : (backwardsWord axis (allowed r S h J D i))\range (axis-J)={axis-i} := by
  ext k; rw [mem_sdiff,mem_range,mem_singleton]; constructor
  · rintro ⟨mem,ne⟩; obtain ⟨j,hj,rfl⟩ := mem_image.mp mem; have cap := L.word_cap hi hj; have eq := ((L.end_slots hi j (by omega)).1).mp hj; rw [eq]
  · rintro rfl; have le := L.labels i hi; exact ⟨mem_image.mpr ⟨i,((L.end_slots hi i le).1).mpr rfl,rfl⟩,by omega⟩
end Layout

private lemma prefix_mark {z : ℝ} (s : Finset ℕ) {c j : ℕ} (mark : s\range c={j}) : prefixValue s z c+z^j=packet s z := by
  have e : (s\(s∩range c))=s\range c := by ext i; simp
  have v := sum_sdiff (f := (z^·)) (show s∩range c⊆s from inter_subset_left); rw [e,mark,sum_singleton] at v; exact (add_comm ..).trans v

private lemma prefix_inj {I : Type*} {z : ℝ} (big : 1<z) (s : I → Finset ℕ) (c : ℕ) (pos : I → ℕ) (inj : Function.Injective pos)
    (hi : ∀ i,s i\range c={pos i}) (full : ∀ i j,packet (s i) z=packet (s j) z) : Function.Injective (fun i=>prefixValue (s i) z c) := by
  intro i j eq; have e := full i j; rw [←prefix_mark _ (hi i),←prefix_mark _ (hi j),show prefixValue (s i) z c=_ from eq] at e
  exact inj ((pow_right_injective₀ (zero_lt_one.trans big) big.ne') (add_left_cancel e))

private lemma signature (s t : Fin 8 → Finset ℕ) (z y : ℝ) (q : ℕ) (p : Fin 8) (pos : 0<z)
    (other : ∀ i,i≠p → prefixValue (s i) (z^8) q=prefixValue (t i) (z^8) q) :
    backwards (pack s) z y (8*q)=backwards (pack t) z y (8*q) ↔ prefixValue (s p) (z^8) q=prefixValue (t p) (z^8) q := by
  rw [backwards,backwards,div_left_inj' (pow_ne_zero _ pos.ne'),add_right_inj,round_packet,round_packet]
  rw [←sum_erase_add univ (fun i=>z^i.val*prefixValue (s i) (z^8) q) (mem_univ p),←sum_erase_add univ (fun i=>z^i.val*prefixValue (t i) (z^8) q) (mem_univ p)]
  have rest : ∑ i∈univ.erase p,z^i.val*prefixValue (s i) (z^8) q=∑ i∈univ.erase p,z^i.val*prefixValue (t i) (z^8) q := sum_congr rfl (fun i hi=>congrArg (_*·) (other i (mem_erase.mp hi).1))
  rw [rest,add_right_inj,mul_right_inj' (pow_ne_zero _ pos.ne')]

/-- The right and left identification levels, independent of the other
choice, with no generic-position assumption on the real number z besides
strict monotonicity of its powers. -/
theorem label_checkpoints {I J : Type*} (R : J → Finset ℕ) (L : I → Finset ℕ) (pulse mask : Finset ℕ) (c rightCut leftCut : ℕ)
    (rc : rightCut≤c) (lc : c≤leftCut) (early : ∀ j,R j⊆range c) (late : ∀ i,∀ k∈L i,c≤k)
    (rp : J → ℕ) (lp : I → ℕ) (ri : Function.Injective rp) (li : Function.Injective lp) (rh : ∀ j,R j\range rightCut={rp j}) (lh : ∀ i,L i\range leftCut={lp i})
    {z y M : ℝ} (z1 : 1<z) (mn : M≠0) (right : ∀ i j,packet (R i) (z^8)=packet (R j) (z^8)) (left : ∀ i j,packet (L i) (z^8)=packet (L j) (z^8)) :
    let Y := fun i j p=>M⁻¹*backwards (pack (eightRows (R j) (L i) pulse mask)) z y (8*p)
    (∀ i j i' j',Y i j rightCut=Y i' j' rightCut ↔ j=j') ∧ (∀ i j i' j',Y i j leftCut=Y i' j' leftCut ↔ i=i') := by
  let rows := fun i j=>eightRows (R j) (L i) pulse mask
  have α := one_lt_pow₀ z1 (by decide : 8≠0); have zp := zero_lt_one.trans z1
  have emp (i) : prefixValue (L i) (z^8) rightCut=0 := by
    have e : L i∩range rightCut=∅ := by apply eq_empty_iff_forall_notMem.mpr; intro n mem; obtain ⟨p,q⟩ := mem_inter.mp mem; have := late i n p; have := mem_range.mp q; omega
    rw [prefixValue,e,packet,sum_empty]
  have full (j) : prefixValue (R j) (z^8) leftCut=packet (R j) (z^8) := by rw [prefixValue,inter_eq_left.mpr ((early j).trans (range_mono lc))]
  constructor <;> intro i j i' j'
  · rw [mul_right_inj' (inv_ne_zero mn)]; apply (signature (rows i j) (rows i' j') z y rightCut 7 zp ?_).trans ((prefix_inj α R rightCut rp ri rh right).eq_iff)
    intro t ne; by_cases v : t=6; · subst t; exact (emp i).trans (emp i').symm
    simp only [rows,eightRows,if_neg ne,if_neg v]
  · rw [mul_right_inj' (inv_ne_zero mn)]; apply (signature (rows i j) (rows i' j') z y leftCut 6 zp ?_).trans ((prefix_inj α L leftCut lp li lh left).eq_iff)
    intro t ne; by_cases v : t=7; · subst t; exact (full j).trans ((right j j').trans (full j').symm)
    simp only [rows,eightRows,if_neg v,if_neg ne]
end SynchronousBinary.Six.Word
