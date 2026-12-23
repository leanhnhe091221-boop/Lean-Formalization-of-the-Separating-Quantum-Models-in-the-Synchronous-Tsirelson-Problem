import SynchronousBinary.Six.Analysis.SixIsolatedBands

/-! Integer coordinates of the central and auxiliary deletion bands. The
mask is on spatial residue six after reversal of exponent order. Intervals
are open, so their two bounding mask sites are never removed. -/
noncomputable section
namespace SynchronousBinary.Six.Word
open Finset
open scoped Classical

structure SpatialWindow where
  left : ℤ
  right : ℤ
  proper : left<right
  maskLeft : left%8=6
  maskRight : right%8=6
 deriving DecidableEq

namespace Atlas
variable {m N : ℕ} {W : AlgebraicWord m N} {S T : Finset ℕ} (A : Atlas W S T)
def coordinate (origin p : ℕ) : ℤ := (origin:ℤ)-p
def omitWindows (k origin : ℕ) (windows : Finset SpatialWindow) := (range k).filter (fun q=>∃ w∈windows,w.left<coordinate origin (8*q) ∧ coordinate origin (8*q)<w.right)
lemma omitted_at {k origin q : ℕ} (qk : q<k) (windows : Finset SpatialWindow) : q∈omitWindows k origin windows ↔ ∃ w∈windows,w.left<coordinate origin (8*q) ∧ coordinate origin (8*q)<w.right := by simp only [omitWindows,mem_filter,mem_range,qk,true_and]
lemma mask_read {origin : ℕ} {windows : Finset SpatialWindow} (holes : A.holes=omitWindows A.k origin windows) {q : ℕ} (qk : q<A.k) (i : S) (j : T) :
    8*q∈A.word i j ↔ ¬∃ w∈windows,w.left<coordinate origin (8*q) ∧ coordinate origin (8*q)<w.right := by
  have e := packed_bit (A.sched i j) (0:Fin 8) q
  change (8*q+0∈A.word i j) ↔ q∈A.mask at e; rw [Nat.add_zero] at e
  rw [e]; change q∈range A.k\A.holes ↔ _; rw [mem_sdiff,mem_range,holes,omitted_at qk, and_iff_right qk]

lemma left_round {i : S} {q : ℕ} (qa : q≤A.axis) : q∈A.L i ↔ A.axis-q∈allowed W.s S (m^120) A.J A.D i.val := by
  have bound := A.leftBound
  constructor
  · intro mem; obtain ⟨n,hn,e⟩ := mem_image.mp mem; change A.axis-n=q at e; have bn := A.leftLayout.word_cap i.property hn; rwa [show A.axis-q=n by omega]
  · intro mem; exact mem_image.mpr ⟨_,mem,by change A.axis-(A.axis-q)=q; omega⟩

/-- In an entire central band, on either side of the inter-word seam, only
the one designated deletion from each label can occur. -/
lemma central_digits {q : ℕ} (lo : A.D≤q+18*m^120) (hi : q+A.D≤A.axis+18*m^120) (qa : q≤A.axis) (i : S) (j : T) :
    (8*q+7∈A.word i j ↔ q=A.D+j.val) ∧ (8*q+6∈A.word i j ↔ q=A.axis-(A.D+i.val)) := by
  have right := packed_bit (A.sched i j) (7:Fin 8) q; have left := packed_bit (A.sched i j) (6:Fin 8) q
  change (8*q+7∈A.word i j) ↔ q∈A.R j at right; change (8*q+6∈A.word i j) ↔ q∈A.L i at left
  have De : A.D=2*W.n := rfl
  have le := A.leftLayout.labels i.val i.property; have axis := A.leftBound
  rw [right,left,A.left_round qa,A.rightLayout.high_end_band j.property lo,A.leftLayout.high_end_band i.property (by omega)]
  constructor; · rfl
  · omega

lemma aux_right_digits {q : ℕ} (low : A.D≤q+169*m^120) (high : q+150*m^120≤A.D) (i : S) (j : T) :
    (8*q+7∈A.word i j ↔ ∃ t∈T,q=A.D-160*m^120+t ∧ j.val≠t) ∧ 8*q+6∉A.word i j := by
  have De : A.D=2*W.n := rfl
  have rb := A.rightBound
  have right := packed_bit (A.sched i j) (7:Fin 8) q; have left := packed_bit (A.sched i j) (6:Fin 8) q
  refine ⟨right.trans (A.rightLayout.reflected_band j.property low high),fun mem=>?_⟩
  have hl := (A.shape.2 i q (left.mp mem)).1; omega

lemma aux_left_digits {q : ℕ} (qa : q≤A.axis) (low : A.D≤A.axis-q+169*m^120) (high : A.axis-q+150*m^120≤A.D) (i : S) (j : T) :
    (8*q+6∈A.word i j ↔ ∃ t∈S,q=A.axis-(A.D-160*m^120+t) ∧ i.val≠t) ∧ 8*q+7∉A.word i j := by
  have De : A.D=2*W.n := rfl
  have bound := A.leftBound; have rb := A.rightBound; have room := A.leftLayout.room; have big := A.leftLayout.large
  have right := packed_bit (A.sched i j) (7:Fin 8) q; have left := packed_bit (A.sched i j) (6:Fin 8) q
  constructor
  · change (8*q+6∈A.word i j) ↔ q∈A.L i at left; rw [left,A.left_round qa,A.leftLayout.reflected_band i.property low high]
    constructor <;> rintro ⟨t,ht,eq,ne⟩ <;> refine ⟨t,ht,?_,ne⟩ <;> have lt := A.leftLayout.labels t ht <;> omega
  · intro mem; have h := mem_range.mp (A.shape.1 j (right.mp mem)); omega

lemma quiet_lanes {q : ℕ} (early : q<A.u) (i : S) (j : T) {d : Fin 8} (lo : 1≤d.val) (hi : d.val≤5) : 8*q+d.val∉A.word i j := by
  have n0 : d≠0 := by intro eq; subst d; simp at lo
  have n6 : d≠6 := by intro eq; subst d; norm_num at hi
  have n7 : d≠7 := by intro eq; subst d; norm_num at hi
  rw [packed_bit (A.sched i j) d q]; simp only [sched,eightRows,if_neg n0,if_neg n6,if_neg n7]; intro h
  obtain ⟨t,_,a⟩ := mem_slide.mp h; omega

/-- Physical displacement of a packed exponent, including the actual root
cut. These sites are all on its nonwrapping side if they precede the pulse. -/
lemma position_exp {a p : ℕ} (ak : a≤A.K) (before : p<a) :
    ∃ n : Fin A.K,position A.K a n.val=p ∧ n.val=a-1-p := by
  let n : Fin A.K := ⟨a-1-p,by omega⟩; exact ⟨n,by dsimp [n,position]; split_ifs <;> omega,rfl⟩

end Atlas
end SynchronousBinary.Six.Word
