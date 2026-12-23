import SynchronousBinary.Six.Analysis.SixRoundReadings

/-! Recovery of both (independent) scalar labels from an arbitrary closed
binary stream, including the reversed left lane and the complemented mask.
No uniqueness hypothesis on a label stream is supplied. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Six.Word
open Polynomial Finset
open scoped Polynomial Classical

def backwardsWord (p : ℕ) (s : Finset ℕ) := s.image (p-·)
lemma reverse_integral (p : ℕ) (s : Finset ℕ) (bound : ∀ i∈s,i≤p) : integral (backwardsWord p s)=reflectWord p (integral s) := by
  unfold integral backwardsWord reflectWord; rw [image_image,image_image]; apply image_congr; intro i hi; change ((p-i:ℕ):ℤ)=(p:ℤ)-i; exact Nat.cast_sub (bound i hi)
lemma integral_inj : Function.Injective integral := by intro s t e; have eq := congrArg (fun a : Finset ℤ=>a.image Int.toNat) e; simpa only [integral,image_image,show (Int.toNat ∘ Int.ofNat)=id from rfl,Finset.image_id] using eq
lemma subset_unpack {b : Finset ℕ} {k : ℕ} (sub : b⊆range (8*k)) (i : Fin 8) : unpack b i⊆range k := by intro e hm; have q := mem_range.mp (sub ((unpack_bit b i e).mp hm)); apply mem_range.mpr; omega

def eightRows (right left pulse mask : Finset ℕ) (i : Fin 8) : Finset ℕ := if i=7 then right else if i=6 then left else if i=0 then mask else pulse

namespace Layout
variable {r S : Finset ℕ} {h J D : ℕ} (L : Layout r S h J D)
include L
lemma word_cap {s i : ℕ} (hs : s∈S) (hi : i∈allowed r S h J D s) : i≤D+J := by
  have lim := L.labels s hs; have b := L.large; have h := L.room
  simp only [allowed,mem_union,mem_sdiff,mem_insert,mem_singleton] at hi; rcases hi with ⟨m,_⟩|e|e|e
  · have t := L.cover_bounds m; omega
  all_goals omega
end Layout
namespace AlgebraicWord
variable {m N : ℕ} (W : AlgebraicWord m N)
private lemma select_right {S : Finset ℕ} {J : ℕ} (hm : 2≤m) (L : Layout W.s S (m^120) J (2*W.n)) (size : 2*S.card+2≤m) {s : ℕ} (hs : s∈S) (v : Finset ℕ) :
    let A := allowed W.s S (m^120) J (2*W.n)
    packet v W.α=packet (A s) W.α ↔ ∃ i∈S,v=A i := by
  let A := allowed W.s S (m^120) J (2*W.n)
  have es := (W.classify hm L size (integral (A s))).mpr ⟨s,hs,rfl⟩
  change packet v W.α=packet (A s) W.α ↔ _
  rw [←laurent_integral,←laurent_integral,es,W.classify hm L size]
  constructor
  · rintro ⟨i,hi,h⟩; exact ⟨i,hi,integral_inj h⟩
  · rintro ⟨i,hi,h⟩; exact ⟨i,hi,congrArg integral h⟩

private lemma select_left {S : Finset ℕ} {J : ℕ} (hm : 2≤m) (L : Layout W.s S (m^120) J (2*W.n)) (size : 2*S.card+2≤m) {s : ℕ} (hs : s∈S) (p : ℕ) (big : 2*W.n+J≤p) (v : Finset ℕ) :
    let A := fun i=>backwardsWord p (allowed W.s S (m^120) J (2*W.n) i)
    packet v W.α=packet (A s) W.α ↔ ∃ i∈S,v=A i := by
  let A := allowed W.s S (m^120) J (2*W.n); let w := integral v
  have back (i) (hi : i∈S) := reverse_integral p (A i) (fun _ mem=>(L.word_cap hi mem).trans big)
  have cls (b : Finset ℤ) : laurent b W.α=laurent (integral (A s)) W.α ↔ ∃ i∈S,b=integral (A i) := by rw [(W.classify hm L size (integral (A s))).mpr ⟨s,hs,rfl⟩]; exact W.classify hm L size _
  have move (b c : Finset ℤ) : laurent b W.α=laurent (reflectWord p c) W.α ↔ laurent (reflectWord p b) W.α=laurent c W.α := by rw [←W.reflection_eq (p:ℤ) b (reflectWord p c),reflect_twice]
  change packet v W.α=packet (backwardsWord p (A s)) W.α ↔ _
  rw [←laurent_integral v,←laurent_integral (backwardsWord p (A s)),back s hs,move,cls]
  constructor
  · rintro ⟨i,hi,e⟩; refine ⟨i,hi,integral_inj ?_⟩; rw [back i hi,←e,reflect_twice]
  · rintro ⟨i,hi,e⟩; exact ⟨i,hi,by rw [e,back i hi,reflect_twice]⟩

/-- Full classification of the packed 8k-bit words for a fixed clock with a
long pulse and a short window of omitted mask bits. All four lane checks are
made on the very same packed competitor. -/
theorem unpack_choices (hm : 2≤m) {S T : Finset ℕ} {J P : ℕ}
    (LL : Layout W.s S (m^120) J (2*W.n)) (RR : Layout W.s T (m^120) P (2*W.n)) (sSize : 2*S.card+2≤m) (tSize : 2*T.card+2≤m)
    {l r : ℕ} (hl : l∈S) (hr : r∈T) (axis k : ℕ) (big : 2*W.n+J≤axis)
    (pulse omitted : Finset ℕ) (omitIn : omitted⊆range k)
    (rigid : ∀ Z∈({pulse,omitted}:Finset (Finset ℕ)), ∀ v : Finset ℕ,packet v W.α=packet Z W.α → v=Z)
    (b : Finset ℕ) (bsub : b⊆range (8*k)) :
    let sched := fun i j=>eightRows (allowed W.s T (m^120) P (2*W.n) j) (backwardsWord axis (allowed W.s S (m^120) J (2*W.n) i)) pulse (range k\omitted)
    packet b W.gamma=packet (pack (sched l r)) W.gamma ↔ ∃ i∈S,∃ j∈T,b=pack (sched i j) := by
  let A := fun i=>backwardsWord axis (allowed W.s S (m^120) J (2*W.n) i); let B := allowed W.s T (m^120) P (2*W.n)
  let mask := range k\omitted; let sched := fun i j=>eightRows (B j) (A i) pulse mask
  change packet b W.gamma=packet (pack (sched l r)) W.gamma ↔ _
  rw [W.decode]; constructor
  · intro eq
    have e7 : packet (unpack b 7) W.α=packet (B r) W.α := eq 7
    have e6 : packet (unpack b 6) W.α=packet (A l) W.α := eq 6
    obtain ⟨i,hi,ei⟩ := (W.select_left hm LL sSize hl axis big _).mp e6
    obtain ⟨j,hj,ej⟩ := (W.select_right hm RR tSize hr _).mp e7
    have e0 : packet (unpack b 0) W.α=packet mask W.α := eq 0
    have comp (z : Finset ℕ) (sub : z⊆range k) : packet (range k\z) W.α+packet z W.α=packet (range k) W.α := sum_sdiff sub
    have diff := comp (unpack b 0) (subset_unpack bsub 0); have orig := comp omitted omitIn
    rw [e0] at diff; change packet mask W.α+_= _ at orig
    have label := rigid omitted (by simp) _ (show packet (range k\unpack b 0) W.α=packet omitted W.α by linarith only [diff,orig])
    have em : unpack b 0=mask := by
      dsimp only [mask]; rw [←label]; ext n; simp only [mem_sdiff,not_and]; have sub := subset_unpack bsub 0
      by_cases h : n∈unpack b 0
      · have mem := sub h; simp [h,mem]
      · simp [h]
    refine ⟨i,hi,j,hj,(pack_unpack b).symm.trans (congrArg pack (funext (fun θ=>?_)))⟩
    by_cases u : θ=7; · subst θ; exact ej
    by_cases v : θ=6; · subst θ; exact ei
    by_cases z : θ=0; · subst θ; exact em
    have e := eq θ; simp only [sched,eightRows,if_neg u,if_neg v,if_neg z] at e ⊢
    exact rigid pulse (by simp) _ e
  · rintro ⟨i,hi,j,hj,rfl⟩ θ
    rw [unpack_pack]; change packet (sched i j θ) W.α=packet (sched l r θ) W.α
    by_cases u : θ=7; · subst θ; exact (W.select_right hm RR tSize hr _).mpr ⟨j,hj,rfl⟩
    by_cases v : θ=6; · subst θ; exact (W.select_left hm LL sSize hl axis big _).mpr ⟨i,hi,rfl⟩
    simp only [sched,eightRows,if_neg u,if_neg v]
end AlgebraicWord
end SynchronousBinary.Six.Word
