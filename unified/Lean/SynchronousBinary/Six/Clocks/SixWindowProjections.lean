import SynchronousBinary.Six.Clocks.SixWindowDigits

/-! Operator-valued readout of both complementary auxiliary deletions: all
sites except the marked one keep the identity, and the marked site keeps
precisely the original label projection (not its complement). -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Six.Word.AuxLayout.Realized
open Finset Real Front SynchronousBinary.Six.Path Flow BlockTrace
open scoped Real Classical CStarAlgebra ComplexOrder
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] {l : I→ℕ} {r : J→ℕ} {m N : ℕ} {W : AlgebraicWord m N}
variable {C : Codes l r} {U : AuxLayout l r} {A : Atlas W C.S C.T} {i₀ : C.S} {j₀ : C.T} {B : FiniteModel} {F : Resolution C.S (Coeff B)} {E : Resolution C.T (Coeff B)} {δ : ℝ}
variable (R : Realized C U A i₀ j₀ B F E δ)
variable {D : Type} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] (L : Resolution C.S D) (V : Resolution C.T D)

private lemma complement_field {K : Type} [Fintype K] [DecidableEq K] (P : Resolution K D) (k : K) : 1-Word.diagonal P (fun i=>if i≠k then 1 else 0)=P.proj k := by
  change 1-(∑ i,(if i≠k then (1:ℝ) else 0) • P.proj i)=_; rw [sub_eq_iff_eq_add]; rw [←P.total]; calc _ = ∑ i,((if i=k then P.proj i else 0)+(if i≠k then (1:ℝ) else 0) • P.proj i) := by apply sum_congr rfl; intro i _; by_cases z : i=k <;> simp [z]
                                                                                           _ = _ := by rw [sum_add_distrib,Finset.sum_ite_eq']; simp

lemma left_keep (fit : U.Fits C m) (bands : A.Bands (2*m)) (axis : A.axis=C.axis A.D) (cut : A.c=C.cut A.D) (k : I) (n : Fin (R.plan.gap R.ak (R.left k)).len) :
    let t := R.plan.site R.ak (R.left k) n
    (A.actualSite i₀ j₀ L V R.ak R.mp R.bounds t).keep=if R.xcoord (R.left k) n= -(l k:ℤ)-1280*(m^120:ℕ) then L.proj (C.left k) else 1 := by
  let t := R.plan.site R.ak (R.left k) n; let p := R.exponent (R.left k) n; let x := R.xcoord (R.left k) n
  have loc := R.near_left fit k n; change 8*(A.D+160*m^120-2*(2*m))≤p+1 ∧ _ at loc
  have width := bands.narrow; have size := fit.codes; have hp : 0<m := by have pos := A.hm; omega
  have left : ¬p<8*A.c := by rw [cut]; dsimp [Codes.cut]; omega
  have bit (i : C.S) : p∈A.word i j₀ ↔ x= -(l k:ℤ)-1280*(m^120:ℕ) ∧ i≠C.left k := by
    have e := R.left_readout fit bands axis k n (C.left.symm i) (C.right.symm j₀); simp only [C.left.apply_symm_apply,C.right.apply_symm_apply] at e; exact e.trans (and_congr_right (fun _=>not_congr C.left.symm_apply_eq))
  change 1-(A.actualSite i₀ j₀ L V R.ak R.mp R.bounds t).pvm.field (A.actualSite i₀ j₀ L V R.ak R.mp R.bounds t).bit=if x=_ then _ else _
  rw [A.actual_digit i₀ j₀ L V R.ak R.mp R.bounds]; change 1-(if p<8*A.c then _ else Word.diagonal L (fun i=>if p∈A.word i j₀ then 1 else 0))=_; rw [if_neg left]
  by_cases e : x= -(l k:ℤ)-1280*(m^120:ℕ)
  · simp only [bit,e,true_and,if_true]; exact complement_field L (C.left k)
  · simp only [bit,e,false_and,if_false]; rw [diagonal_const,zero_smul,sub_zero]

lemma right_keep (fit : U.Fits C m) (bands : A.Bands (2*m)) (axis : A.axis=C.axis A.D) (cut : A.c=C.cut A.D) (k : J) (n : Fin (R.plan.gap R.ak (R.right k)).len) :
    let t := R.plan.site R.ak (R.right k) n
    (A.actualSite i₀ j₀ L V R.ak R.mp R.bounds t).keep=if R.xcoord (R.right k) n=(r k:ℤ)+1280*(m^120:ℕ) then V.proj (C.right k) else 1 := by
  let t := R.plan.site R.ak (R.right k) n; let p := R.exponent (R.right k) n; let x := R.xcoord (R.right k) n
  have loc := R.near_right fit k n; change _ ∧ p+1≤8*(A.D-160*m^120+2*(2*m))+8 at loc
  have width := bands.narrow; have size := fit.codes; have hp : 0<m := by have pos := A.hm; omega
  have side : p<8*A.c := by rw [cut]; dsimp [Codes.cut]; have big : 800*m^120<A.D := A.leftLayout.large; omega
  have bit (j : C.T) : p∈A.word i₀ j ↔ x=(r k:ℤ)+1280*(m^120:ℕ) ∧ j≠C.right k := by
    have e := R.right_readout fit bands axis k n (C.left.symm i₀) (C.right.symm j); simp only [C.left.apply_symm_apply,C.right.apply_symm_apply] at e; exact e.trans (and_congr_right (fun _=>not_congr C.right.symm_apply_eq))
  change 1-(A.actualSite i₀ j₀ L V R.ak R.mp R.bounds t).pvm.field (A.actualSite i₀ j₀ L V R.ak R.mp R.bounds t).bit=if x=_ then _ else _
  rw [A.actual_digit i₀ j₀ L V R.ak R.mp R.bounds]; change 1-(if p<8*A.c then Word.diagonal V (fun j=>if p∈A.word i₀ j then 1 else 0) else _)=_; rw [if_pos side]
  by_cases e : x=(r k:ℤ)+1280*(m^120:ℕ)
  · simp only [bit,e,true_and,if_true]; exact complement_field V (C.right k)
  · simp only [bit,e,false_and,if_false]; rw [diagonal_const,zero_smul,sub_zero]

/-- Central keep projection: precisely the indicated left or right label
is deleted if this coordinate is active. -/
theorem middle_keep (fit : U.Fits C m) (bands : A.Bands (2*m)) (axis : A.axis=C.axis A.D) (cut : A.c=C.cut A.D) (n : Fin (R.plan.gap R.ak R.middle).len) :
    let t := R.plan.site R.ak R.middle n; let x := R.xcoord R.middle n
    (A.actualSite i₀ j₀ L V R.ak R.mp R.bounds t).keep=1-((∑ i,if x= -(l i:ℤ) then L.proj (C.left i) else 0)+(∑ j,if x=(r j:ℤ) then V.proj (C.right j) else 0)) := by
  let t := R.plan.site R.ak R.middle n; let p := R.exponent R.middle n; let x := R.xcoord R.middle n; let q := p/8
  have read (i : C.S) (j : C.T) : p∈A.word i j ↔ x= -(l (C.left.symm i):ℤ) ∨ x=(r (C.right.symm j):ℤ) := by simpa only [C.left.apply_symm_apply,C.right.apply_symm_apply] using R.central_readout fit bands axis n (C.left.symm i) (C.right.symm j)
  have lside (i) (e : x= -(l i:ℤ)) : ¬p<8*A.c := by
    have coord := (C.central_coords A.D i (C.right.symm j₀)).1; have fit := C.js _ (C.left i).property
    change Atlas.coordinate (C.origin A.D) p=_ at e; dsimp only [Atlas.coordinate] at e coord; have hp : p=8*(C.axis A.D-(A.D+(C.left i).val))+6 := by omega
    rw [hp,cut]; dsimp [Codes.axis,Codes.gap]; omega
  have rside (j) (e : x=(r j:ℤ)) : p<8*A.c := by
    have coord := (C.central_coords A.D (C.left.symm i₀) j).2; have fit := C.jt _ (C.right j).property
    change Atlas.coordinate (C.origin A.D) p=_ at e; dsimp only [Atlas.coordinate] at e coord; have hp : p=8*(A.D+(C.right j).val)+7 := by omega
    rw [hp,cut]; dsimp [Codes.cut]; omega
  change 1-(A.actualSite i₀ j₀ L V R.ak R.mp R.bounds t).pvm.field (A.actualSite i₀ j₀ L V R.ak R.mp R.bounds t).bit=1-_; rw [A.actual_digit i₀ j₀ L V R.ak R.mp R.bounds]; apply congrArg ((1:D)-·)
  change (if p<8*A.c then Word.diagonal V (fun j=>if p∈A.word i₀ j then 1 else 0) else Word.diagonal L (fun i=>if p∈A.word i j₀ then 1 else 0))=(∑ i,if x= -(l i:ℤ) then L.proj (C.left i) else 0)+(∑ j,if x=(r j:ℤ) then V.proj (C.right j) else 0)
  by_cases le : p<8*A.c
  · have off (i) : x≠ -(l i:ℤ) := fun e=>lside i e le
    simp only [if_pos le,read,off,false_or,if_false,sum_const_zero,zero_add]
    change (∑ j : C.T,(if x=(r (C.right.symm j):ℤ) then (1:ℝ) else 0) • V.proj j)=_
    rw [←C.right.sum_comp]; apply sum_congr rfl; intro j _; rw [C.right.symm_apply_apply]; split_ifs <;> simp
  · have off (j) : x≠(r j:ℤ) := fun e=>le (rside j e)
    simp only [if_neg le,read,off,or_false,if_false,sum_const_zero,add_zero]
    change (∑ i : C.S,(if x= -(l (C.left.symm i):ℤ) then (1:ℝ) else 0) • L.proj i)=_
    rw [←C.left.sum_comp]; apply sum_congr rfl; intro i _; rw [C.left.symm_apply_apply]; split_ifs <;> simp

end SynchronousBinary.Six.Word.AuxLayout.Realized
