import SynchronousBinary.Six.Analysis.SixWholeReplacement

/-! Exact binary digits at every site of each named window. All four
indicator types are read in the *same* physical orientation. Mask and pulse
bits are ruled out using the actual period and its chosen omission set. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
noncomputable section
namespace SynchronousBinary.Six.Word.AuxLayout.Realized
open Finset Real Front SynchronousBinary.Six.Path BlockTrace
open scoped Real Classical CStarAlgebra ComplexOrder
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] {l : I→ℕ} {r : J→ℕ} {m N : ℕ} {W : AlgebraicWord m N}
variable {C : Codes l r} {U : AuxLayout l r} {A : Atlas W C.S C.T} {i₀ : C.S} {j₀ : C.T} {B : FiniteModel} {F : Resolution C.S (Coeff B)} {E : Resolution C.T (Coeff B)} {δ : ℝ}
variable (R : Realized C U A i₀ j₀ B F E δ)

def xcoord (w : R.plan.windows) (n : Fin (R.plan.gap R.ak w).len) := Atlas.coordinate (C.origin A.D) (R.exponent w n)
private lemma candidates (w : R.plan.windows) (n : Fin (R.plan.gap R.ak w).len) (early : R.exponent w n/8<A.u) (i : C.S) (j : C.T) :
    let p := R.exponent w n; let q := p/8
    p∈A.word i j ↔ (p=8*q+6 ∧ q∈A.L i) ∨ (p=8*q+7 ∧ q∈A.R j) := by
  let p := R.exponent w n; let q := p/8; have kp : p<8*A.k := position_lt R.ak (R.plan.site R.ak w n).isLt
  let v : Fin 8 := ⟨p%8,Nat.mod_lt _ (by decide)⟩; have eq : 8*q+v.val=p := by dsimp [v,q]; omega
  have read := packed_bit (A.sched i j) v q; rw [eq] at read; change p∈A.word i j ↔ (p=8*q+6 ∧ q∈A.L i) ∨ (p=8*q+7 ∧ q∈A.R j)
  have no : v.val=0 → p∉A.word i j := by
    intro z; have qp : 8*q=p := by omega
    have e := A.mask_read R.plan.holes (q:=q) (by dsimp [q]; omega) i j; rw [qp] at e
    exact fun h=>e.mp h ⟨w,w.property,R.inside w n⟩
  by_cases a : v=7
  · rw [a] at read; change p∈A.word i j ↔ q∈A.R j at read; have en : v.val=7 := congrArg Fin.val a
    constructor
    · intro m; exact Or.inr ⟨by omega,read.mp m⟩
    · rintro (⟨le,_⟩|⟨_,e⟩)
      · omega
      · exact read.mpr e
  by_cases b : v=6
  · rw [b] at read; change p∈A.word i j ↔ q∈A.L i at read; have en : v.val=6 := congrArg Fin.val b
    constructor
    · intro m; exact Or.inl ⟨by omega,read.mp m⟩
    · rintro (⟨_,e⟩|⟨le,_⟩)
      · exact read.mpr e
      · omega
  have d : v.val≠6 := fun e=>b (Fin.ext e); have f : v.val≠7 := fun e=>a (Fin.ext e)
  have off : p∉A.word i j := by
    by_cases zero : v.val=0; · exact no zero
    have e := A.quiet_lanes early i j (d:=v) (by omega) (by have z := v.isLt; omega); rwa [eq] at e
  exact iff_of_false off (by rintro (⟨e,_⟩|⟨e,_⟩) <;> omega)

lemma central_readout (fit : U.Fits C m) (bands : A.Bands (2*m)) (axis : A.axis=C.axis A.D) (n : Fin (R.plan.gap R.ak R.middle).len) (i : I) (j : J) :
    R.exponent R.middle n∈A.word (C.left i) (C.right j) ↔ R.xcoord R.middle n= -(l i:ℤ) ∨ R.xcoord R.middle n=(r j:ℤ) := by
  let h := m^120; let p := R.exponent R.middle n; let q := p/8; let x := R.xcoord R.middle n
  have loc := R.near_middle fit n; have width := bands.narrow; have late := bands.late; have ax := A.leftBound; have sep := A.rightBound; have big := A.leftLayout.large; have D : A.D=2*W.n := rfl
  change 8*(A.D-2*(2*m))≤p+1 ∧ p+1≤8*(A.D+2*(2*m))+8 at loc
  have hp : 0<m := by have h := A.hm; omega
  have room : A.D≤q+18*h ∧ q+A.D≤A.axis+18*h ∧ q≤A.axis ∧ q<A.u := by dsimp only [q,h] at *; dsimp only [p] at *; omega
  have rule := A.central_digits room.1 room.2.1 room.2.2.1 (C.left i) (C.right j)
  have eqL := packed_bit (A.sched (C.left i) (C.right j)) (6:Fin 8) q; have eqR := packed_bit (A.sched (C.left i) (C.right j)) (7:Fin 8) q
  change _ ↔ q∈A.L (C.left i) at eqL; change _ ↔ q∈A.R (C.right j) at eqR
  have lc := C.central_coords A.D i j; rw [←axis] at lc
  have left : x= -(l i:ℤ) ↔ p=8*q+6 ∧ q=A.axis-(A.D+(C.left i).val) := by dsimp only [x,xcoord,Atlas.coordinate] at *; dsimp only [q]; omega
  have right : x=(r j:ℤ) ↔ p=8*q+7 ∧ q=A.D+(C.right j).val := by dsimp only [x,xcoord,Atlas.coordinate] at *; dsimp only [q]; omega
  have ca : p∈A.word (C.left i) (C.right j) ↔ (p=8*q+6 ∧ q∈A.L (C.left i)) ∨ (p=8*q+7 ∧ q∈A.R (C.right j)) := R.candidates R.middle n room.2.2.2 _ _
  change p∈A.word _ _ ↔ x=_ ∨ x=_; rw [ca,left,right]; exact or_congr (and_congr_right (fun _=>eqL.symm.trans rule.2)) (and_congr_right (fun _=>eqR.symm.trans rule.1))

private lemma same_band {K : Type} (v : K→SpatialWindow) (sep : ∀ i j,i≠j → (v i).right≤(v j).left ∨ (v j).right≤(v i).left) {x : ℤ} {i j : K}
    (a : (v i).left<x ∧ x<(v i).right) (b : (v j).left<x ∧ x<(v j).right) : i=j := by by_contra ne; have e := sep i j ne; omega

lemma left_readout (fit : U.Fits C m) (bands : A.Bands (2*m)) (axis : A.axis=C.axis A.D) (k : I) (n : Fin (R.plan.gap R.ak (R.left k)).len) (i : I) (j : J) :
    R.exponent (R.left k) n∈A.word (C.left i) (C.right j) ↔ R.xcoord (R.left k) n= -(l k:ℤ)-1280*(m^120:ℕ) ∧ i≠k := by
  let h := m^120; let p := R.exponent (R.left k) n; let q := p/8; let x := R.xcoord (R.left k) n
  have loc := R.near_left fit k n; have width := bands.narrow; have late := bands.late; have ax := A.leftBound; have cap := bands.span; have big := A.leftLayout.large; have D : A.D=2*W.n := rfl
  change 8*(A.D+160*m^120-2*(2*m))≤p+1 ∧ p+1≤8*(A.D+160*m^120+2*(2*m))+8 at loc
  have hp : 0<m := by have h := A.hm; omega
  have sep := A.rightBound
  have room : q≤A.axis ∧ A.D≤A.axis-q+169*h ∧ A.axis-q+150*h≤A.D ∧ q<A.u := by dsimp only [q,h,p] at *; omega
  have rule := A.aux_left_digits room.1 room.2.1 room.2.2.1 (C.left i) (C.right j)
  have ca : p∈A.word (C.left i) (C.right j) ↔ (p=8*q+6 ∧ q∈A.L (C.left i)) ∨ (p=8*q+7 ∧ q∈A.R (C.right j)) := R.candidates (R.left k) n room.2.2.2 _ _
  have left (t : I) : x= -(l t:ℤ)-1280*h ↔ p=8*q+6 ∧ q=A.axis-(A.D-160*h+(C.left t).val) := by
    have eq := (C.reflected_coords (D:=A.D) (h:=h) (by dsimp only [h]; omega) t j).1; rw [←axis] at eq; dsimp only [x,xcoord,Atlas.coordinate,p,q] at *; omega
  have Rbit := packed_bit (A.sched (C.left i) (C.right j)) (7:Fin 8) q; have Lbit := packed_bit (A.sched (C.left i) (C.right j)) (6:Fin 8) q
  change p∈A.word _ _ ↔ x=_ ∧ i≠k; rw [ca]; constructor
  · rintro (⟨side,bit⟩|⟨_,bit⟩)
    · obtain ⟨v,hv,eq,ne⟩ := rule.1.mp (Lbit.mpr bit); let t := C.left.symm ⟨v,hv⟩; have label : (C.left t).val=v := congrArg Subtype.val (C.left.apply_symm_apply _)
      have coord := (left t).mpr ⟨side,by rwa [label]⟩; have here := R.inside (R.left k) n; have at' := U.left_inside t
      change (U.left k).left+8*(-160*(h:ℤ))<x ∧ x<(U.left k).right+8*(-160*(h:ℤ)) at here
      have same : t=k := same_band U.left U.left_sep at' (by omega)
      rw [←same]; exact ⟨coord,fun e=>ne (e.symm ▸ label)⟩
    · exact (rule.2 (Rbit.mpr bit)).elim
  · rintro ⟨coord,ne⟩; obtain ⟨p6,eq⟩ := (left k).mp coord; left; refine ⟨p6,Lbit.mp (rule.1.mpr ⟨_,(C.left k).property,eq,?_⟩)⟩
    exact fun e=>ne (C.left.injective (Subtype.ext e))

lemma right_readout (fit : U.Fits C m) (bands : A.Bands (2*m)) (axis : A.axis=C.axis A.D) (k : J) (n : Fin (R.plan.gap R.ak (R.right k)).len) (i : I) (j : J) :
    R.exponent (R.right k) n∈A.word (C.left i) (C.right j) ↔ R.xcoord (R.right k) n=(r k:ℤ)+1280*(m^120:ℕ) ∧ j≠k := by
  let h := m^120; let p := R.exponent (R.right k) n; let q := p/8; let x := R.xcoord (R.right k) n
  have loc := R.near_right fit k n; have width := bands.narrow; have late := bands.late; have big := A.leftLayout.large; have D : A.D=2*W.n := rfl
  change 8*(A.D-160*m^120-2*(2*m))≤p+1 ∧ p+1≤8*(A.D-160*m^120+2*(2*m))+8 at loc
  have hp : 0<m := by have h := A.hm; omega
  have room : A.D≤q+169*h ∧ q+150*h≤A.D ∧ q<A.u := by dsimp only [q,h,p] at *; omega
  have rule := A.aux_right_digits room.1 room.2.1 (C.left i) (C.right j)
  have ca : p∈A.word (C.left i) (C.right j) ↔ (p=8*q+6 ∧ q∈A.L (C.left i)) ∨ (p=8*q+7 ∧ q∈A.R (C.right j)) := R.candidates (R.right k) n room.2.2 _ _
  have right (t : J) : x=(r t:ℤ)+1280*h ↔ p=8*q+7 ∧ q=A.D-160*h+(C.right t).val := by
    have eq := (C.reflected_coords (D:=A.D) (h:=h) (by dsimp only [h]; omega) i t).2; dsimp only [x,xcoord,Atlas.coordinate,p,q] at *; omega
  have Rbit := packed_bit (A.sched (C.left i) (C.right j)) (7:Fin 8) q; have Lbit := packed_bit (A.sched (C.left i) (C.right j)) (6:Fin 8) q
  change p∈A.word _ _ ↔ x=_ ∧ j≠k; rw [ca]; constructor
  · rintro (⟨_,bit⟩|⟨side,bit⟩)
    · exact (rule.2 (Lbit.mpr bit)).elim
    · obtain ⟨v,hv,eq,ne⟩ := rule.1.mp (Rbit.mpr bit); let t := C.right.symm ⟨v,hv⟩; have label : (C.right t).val=v := congrArg Subtype.val (C.right.apply_symm_apply _)
      have coord := (right t).mpr ⟨side,by rwa [label]⟩; have here := R.inside (R.right k) n; have at' := U.right_inside t
      change (U.right k).left+8*(160*(h:ℤ))<x ∧ x<(U.right k).right+8*(160*(h:ℤ)) at here
      have same : t=k := same_band U.right U.right_sep at' (by omega)
      rw [←same]; exact ⟨coord,fun e=>ne (e.symm ▸ label)⟩
  · rintro ⟨coord,ne⟩; obtain ⟨p7,eq⟩ := (right k).mp coord; right; refine ⟨p7,Rbit.mp (rule.1.mpr ⟨_,(C.right k).property,eq,?_⟩)⟩
    exact fun e=>ne (C.right.injective (Subtype.ext e))

end SynchronousBinary.Six.Word.AuxLayout.Realized
