import SynchronousBinary.Six.Geometry.SixCentralScore

/-! Bijection between the actual long path components and the selected
spatial windows. The proof uses the surviving mask bits themselves, and
at the unique rotating root never identifies the two ends of an open path. -/
set_option maxHeartbeats 1400000
noncomputable section
namespace SynchronousBinary.Six.Word.Atlas
open Finset Real Front SynchronousBinary.Six.Path BlockTrace Cuts
open scoped Classical CStarAlgebra ComplexOrder
variable {m N : ℕ} {W : AlgebraicWord m N} {S T : Finset ℕ} (A : Atlas W S T)

structure WindowPlan (a o : ℕ) where
  windows : Finset SpatialWindow
  residue : o%8=6
  holes : A.holes=omitWindows A.k o windows
  unwrapped : ∀ w∈windows,0≤(o:ℤ)-w.right ∧ (o:ℤ)-w.left<a
  separate : ∀ v∈windows,∀ w∈windows,v≠w → v.right≤w.left ∨ w.right≤v.left
  long : ∀ w∈windows,8<w.right-w.left

variable {A}
def WindowPlan.translate {a o : ℕ} (_ : A.WindowPlan a o) (x : ℤ) := (a:ℤ)-1-o+x
namespace WindowPlan
variable {a o : ℕ} (P : A.WindowPlan a o) (ak : a≤A.K)

lemma translate_bounds (w : P.windows) {x : ℤ} (lo : w.val.left≤x) (hi : x≤w.val.right) : 0≤P.translate x ∧ P.translate x<a := by
  obtain ⟨l,r⟩ := P.unwrapped w w.property; dsimp [translate]; omega

include ak in
def vertex (w : P.windows) (x : ℤ) (lo : w.val.left≤x) (hi : x≤w.val.right) : Fin A.K :=
  ⟨(P.translate x).toNat,by have bounds := P.translate_bounds w lo hi; omega⟩
lemma vertex_val (w : P.windows) (x : ℤ) (lo : w.val.left≤x) (hi : x≤w.val.right) : ((P.vertex ak w x lo hi).val:ℤ)=P.translate x := Int.toNat_of_nonneg (P.translate_bounds w lo hi).1
lemma vertex_position (w : P.windows) (x : ℤ) (lo : w.val.left≤x) (hi : x≤w.val.right) : coordinate o (position A.K a (P.vertex ak w x lo hi).val)=x := by
  have b := P.translate_bounds w lo hi; have eq := P.vertex_val ak w x lo hi; dsimp only [coordinate,position,translate] at *; split_ifs <;> omega
lemma not_inside (w : P.windows) {x : ℤ} (boundary : x=w.val.left ∨ x=w.val.right) : ¬∃ v∈P.windows,v.left<x ∧ x<v.right := by
  rintro ⟨v,hv,l,r⟩; by_cases e : v=w.val; · subst v; omega
  rcases P.separate v hv w w.property e with s|s <;> have := w.val.proper <;> omega

include ak in
lemma dead_boundary (w : P.windows) (x : ℤ) (lo : w.val.left≤x) (hi : x≤w.val.right) (bd : x=w.val.left ∨ x=w.val.right) : P.vertex ak w x lo hi∈A.deadMask a := by
  let n := P.vertex ak w x lo hi; let p := position A.K a n.val
  have coord : coordinate o p=x := P.vertex_position ak w x lo hi
  have xm : x%8=6 := bd.elim (fun e=>e.symm ▸ w.val.maskLeft) (fun e=>e.symm ▸ w.val.maskRight)
  have om := P.residue; have pk : p<8*A.k := position_lt ak n.isLt
  have zero : p%8=0 := by dsimp [coordinate] at coord; omega
  refine mem_filter.mpr ⟨mem_univ _,zero,?_⟩; intro hole; rw [P.holes,omitted_at (q:=p/8) (by omega)] at hole
  rw [show 8*(p/8)=p by omega,coord] at hole; exact P.not_inside w bd hole

include ak in
/-- Exactly one gap with these endpoints, irrespective of any other zeros
coming from the two active measurement lanes. -/
def gap (w : P.windows) : Gap (closedWalls (A.deadMask a)) := by
  let L := P.vertex ak w w.val.left le_rfl w.val.proper.le; let R := P.vertex ak w w.val.right w.val.proper.le le_rfl
  have ll : (L.val:ℤ)=P.translate w.val.left := P.vertex_val ..; have rr : (R.val:ℤ)=P.translate w.val.right := P.vertex_val ..
  refine ⟨⟨L.val,(internal _ _).mpr (P.dead_boundary ak w _ _ _ (Or.inl rfl))⟩,⟨R.val,(internal _ _).mpr (P.dead_boundary ak w _ _ _ (Or.inr rfl))⟩,?_,?_⟩
  · change (L.val:ℤ)<R.val; rw [ll,rr]; dsimp [translate]; linarith only [w.val.proper]
  · intro t ht h; change (L.val:ℤ)<t ∧ t<(R.val:ℤ) at h
    let v : Fin A.K := ⟨t.toNat,by have := R.isLt; omega⟩; have vt : (v.val:ℤ)=t := Int.toNat_of_nonneg (by omega)
    have dead := (internal (A.deadMask a) v).mp (by rwa [vt]); obtain ⟨z,nohole⟩ := (mem_filter.mp dead).2
    let p := position A.K a v.val; change p%8=0 at z; change p/8∉A.holes at nohole
    have posR := P.translate_bounds w w.val.proper.le le_rfl; have va : v.val<a := by omega
    have pk : p<8*A.k := position_lt ak v.isLt; have eq : 8*(p/8)=p := by omega
    apply nohole; rw [P.holes,omitted_at (by omega : p/8<A.k),eq]; refine ⟨w,w.property,?_⟩
    dsimp only [p,position,coordinate]; rw [if_pos va]; dsimp only [translate] at ll rr; omega

lemma gap_ends (w : P.windows) : (P.gap ak w).left.val=P.translate w.val.left ∧ (P.gap ak w).right.val=P.translate w.val.right :=
  ⟨P.vertex_val ak w _ _ _,P.vertex_val ak w _ _ _⟩
lemma gap_len (w : P.windows) : (P.gap ak w).len=(w.val.right-w.val.left-1).toNat := by
  obtain ⟨l,r⟩ := P.gap_ends ak w; rw [Gap.len,l,r]; dsimp [translate]; congr 1; ring

def longGaps (_ : A.WindowPlan a o) := (univ : Finset (Gap (closedWalls (A.deadMask a)))).filter (fun g=>7<g.len)
def component (w : P.windows) : (P.longGaps) := ⟨P.gap ak w,mem_filter.mpr ⟨mem_univ _,by rw [P.gap_len]; have := P.long w w.property; omega⟩⟩
lemma component_injective : Function.Injective (P.component ak) := by
  intro v w e; have eq := congrArg (fun g=>(g.val : Gap (closedWalls (A.deadMask a))).left.val) e; change (P.gap ak v).left.val=(P.gap ak w).left.val at eq; rw [(P.gap_ends ak v).1,(P.gap_ends ak w).1] at eq
  apply Subtype.ext; by_contra ne; have sep := P.separate v v.property w w.property ne; have vl := v.val.proper; have wl := w.val.proper; dsimp only [translate] at eq; omega
lemma component_surjective : Function.Surjective (P.component ak) := by
  intro g; have long := (mem_filter.mp g.property).2; obtain ⟨n,l,r,z,hit⟩ := A.long_meets_hole ak g.val long
  let p := position A.K a n.val; let x := coordinate o p
  have pk : p<8*A.k := position_lt ak n.isLt; change p%8=0 at z; change p/8∈A.holes at hit
  rw [P.holes,omitted_at (by omega : p/8<A.k),show 8*(p/8)=p by omega] at hit; obtain ⟨v,hv,vl,vr⟩ := hit
  let w : P.windows := ⟨v,hv⟩; have u := P.unwrapped v hv; have na : n.val<a := by dsimp only [coordinate] at vl vr; dsimp only [p,position] at *; split_ifs at * <;> have k := n.isLt <;> omega
  have eq : (n.val:ℤ)=P.translate x := by dsimp only [x,p,position,coordinate,translate]; rw [if_pos na]; omega
  refine ⟨w,Subtype.ext (Gap.unique_at (x:=(n.val:ℤ)) ?_ ⟨l,r⟩)⟩
  change (P.gap ak w).left.val<(n.val:ℤ) ∧ (n.val:ℤ)<(P.gap ak w).right.val; rw [(P.gap_ends ak w).1,(P.gap_ends ak w).2,eq]; change v.left<x at vl; change x<v.right at vr; dsimp only [translate]; change _+v.left<_+x ∧ _+x<_+v.right; omega

def equivalence : P.windows ≃ P.longGaps := Equiv.ofBijective (P.component ak) ⟨P.component_injective ak,P.component_surjective ak⟩

end WindowPlan
end SynchronousBinary.Six.Word.Atlas
