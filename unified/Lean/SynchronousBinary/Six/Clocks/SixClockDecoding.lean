import SynchronousBinary.Six.Analysis.SixDecodePacked

/-! Rigidity and decoding at the cofinal degree actually used in the clock.
The pulse and the omitted mask require no assumed uniqueness of Laurent
representations: a uniform degree threshold supplies it. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Six.Word
open Polynomial Finset
open scoped Polynomial Classical
namespace AlgebraicWord
variable {m N : ℕ} (W : AlgebraicWord m N)

private lemma sq_le_two {q : ℕ} (h : 4≤q) : q^2≤2^q := by
  induction q,h using Nat.le_induction with
  | base => decide
  | succ k hk ih => calc (k+1)^2 ≤ k^2*2 := by nlinarith [Nat.mul_le_mul_right k hk]
                         _ ≤ 2^k*2 := Nat.mul_le_mul_right _ ih
                         _ = _ := (pow_succ ..).symm

/-- A word contained in any n+1 consecutive slots is rigid when 2n is the
minimal degree and n is large relative to h; offsets may grow with n. -/
lemma rigid_window (hm : 2≤m) (big : (32*m^120)^2≤W.n) (s : Finset ℕ) {a : ℕ} (box : ∀ i∈s,a ≤ i ∧ i ≤ a+W.n) (v : Finset ℕ)
    (eq : packet v W.α=packet s W.α) : v=s := by
  let h := m^120; let d := 8*h; let q := W.n/d; let l := h*q
  have hp : 0<h := pow_pos (by omega) _; have dp : 0<d := by dsimp [d]; omega
  have qlarge : 2*d≤q := (Nat.le_div_iff_mul_le dp).mpr (by change 2*(8*h)*(8*h)≤W.n; change (32*h)^2≤W.n at big; nlinarith)
  have divEq : W.n%d+d*q=W.n := Nat.mod_add_div ..; have rem := Nat.mod_lt W.n dp
  have nbd : W.n+1≤q^2 := by
    have h := Nat.mul_le_mul_right q qlarge
    have qpos : 1≤q := by omega
    nlinarith only [h,Nat.mul_le_mul_left d qpos,divEq,rem]
  have card : s.card≤W.n+1 := (card_le_card (t := Icc a (a+W.n)) (fun i hi=>mem_Icc.mpr (box i hi))).trans (by rw [Nat.card_Icc]; omega)
  have pc : (s.card:ℝ)≤W.α^l := by
    calc _ ≤ (2:ℝ)^q := by exact_mod_cast card.trans (nbd.trans (sq_le_two (by dsimp [d] at qlarge; omega : 4≤q)))
         _ ≤ (W.α^h)^q := by
           apply pow_le_pow_left₀ (by norm_num)
           have b : (2:ℝ)≤m := by exact_mod_cast hm
           change 2≤W.α^(m^120); nlinarith only [b,W.scale_lower,sq_nonneg ((m:ℝ)-1)]
         _ = _ := (pow_mul W.α h q).symm
  apply integral_inj; apply W.short_unique (integral s) (integral v) (a := a) (b := (a+W.n:ℕ)) (l := l)
  · intro i hi; obtain ⟨j,hj,rfl⟩ := mem_image.mp hi; have b := box j hj; change (a:ℤ)≤(j:ℤ) ∧ (j:ℤ)≤(a+W.n:ℕ); exact ⟨by exact_mod_cast b.1,by exact_mod_cast b.2⟩
  · have e : (integral s).card=s.card := card_image_of_injective s Nat.cast_injective; rwa [e]
  · have le : 8*l≤W.n := by dsimp only [d] at divEq; dsimp [l]; nlinarith only [divEq,Nat.zero_le (W.n%(8*h))]
    have dpos := W.degree_large; omega
  · simpa only [laurent_integral] using eq

/-- Simultaneous recovery of the four spatial indicators (two designated and
two reflected complementary deletions), in addition to arbitrary zero bits. -/
theorem four_markings {S T : Finset ℕ} {J P : ℕ} (LL : Layout W.s S (m^120) J (2*W.n)) (RR : Layout W.s T (m^120) P (2*W.n))
    (axis : ℕ) (bound : 2*W.n+J≤axis) {s r : ℕ} (sm : s∈S) (rm : r∈T) (pulse mask : Finset ℕ) :
    let D := 2*W.n; let h := m^120
    let b := pack (eightRows (allowed W.s T h P D r) (backwardsWord axis (allowed W.s S h J D s)) pulse mask)
    (∀ t∈T,(8*(D+t)+7∈b ↔ r=t) ∧ (8*(D-160*h+t)+7∈b ↔ r≠t)) ∧
    (∀ i∈S,(8*(axis-(D+i))+6∈b ↔ s=i) ∧ (8*(axis-(D-160*h+i))+6∈b ↔ s≠i)) := by
  let D := 2*W.n; let h := m^120; let A := allowed W.s S h J D s; let B := allowed W.s T h P D r
  let sched := eightRows B (backwardsWord axis A) pulse mask; let b := pack sched
  have right (k : ℕ) : (8*k+7∈b) ↔ k∈B := packed_bit sched (7:Fin 8) k
  have left (k : ℕ) (le : k≤axis) : (8*(axis-k)+6∈b) ↔ k∈A := by
    have q : (8*(axis-k)+6∈b) ↔ axis-k∈backwardsWord axis A := packed_bit sched (6:Fin 8) _
    rw [q]; constructor
    · intro v; obtain ⟨j,hj,e⟩ := mem_image.mp v; have cap := (LL.word_cap sm hj).trans bound
      have eq : j=k := by change axis-j=axis-k at e; omega
      exact eq ▸ hj
    · intro mem; exact mem_image.mpr ⟨k,mem,rfl⟩
  refine ⟨fun t ht=>⟨(right _).trans ((RR.end_slots rm t (RR.labels t ht)).2.trans eq_comm),(right _).trans (RR.reflected_slot rm ht)⟩,fun i hi=>?_⟩
  have le := LL.labels i hi; change D+J≤axis at bound
  exact ⟨(left _ (by omega : D+i≤axis)).trans ((LL.end_slots sm i le).2.trans eq_comm),(left _ (by omega : D-160*h+i≤axis)).trans (LL.reflected_slot sm hi)⟩

/-- Decoding now assumes only finite supports, scalar numerical bounds and
membership of the reference labels. Every competitor satisfying the weight
equality really uses exactly one left and one right code. -/
theorem clock_decoding (hm : 2≤m) (bigD : (32*m^120)^2≤W.n) {S T : Finset ℕ} {J P : ℕ} (hs : S.Nonempty) (ht : T.Nonempty)
    (js : ∀ j∈S,j≤J) (jt : ∀ j∈T,j≤P) (room : max J P<m^120) (size : 2*max S.card T.card+2≤m) {l r : ℕ} (hl : l∈S) (hr : r∈T)
    (axis k : ℕ) (big : 2*W.n+J≤axis) (pulse omitted : Finset ℕ) (short : ∀ Z∈({pulse,omitted}:Finset (Finset ℕ)),∃ a : ℕ,∀ i∈Z,a ≤ i ∧ i ≤ a+W.n) (omitIn : omitted⊆range k)
    (b : Finset ℕ) (bsub : b⊆range (8*k)) :
    let sched := fun i j=>eightRows (allowed W.s T (m^120) P (2*W.n) j) (backwardsWord axis (allowed W.s S (m^120) J (2*W.n) i)) pulse (range k\omitted)
    packet b W.gamma=packet (pack (sched l r)) W.gamma ↔ ∃ i∈S,∃ j∈T,b=pack (sched i j) := by
  apply W.unpack_choices hm (W.layout hm hs js (by omega)) (W.layout hm ht jt (by omega)) (by omega) (by omega) hl hr axis k big pulse omitted omitIn _ b bsub
  intro Z mem v eq; obtain ⟨a,cap⟩ := short Z mem; exact W.rigid_window hm bigD Z cap v eq
end AlgebraicWord
end SynchronousBinary.Six.Word
