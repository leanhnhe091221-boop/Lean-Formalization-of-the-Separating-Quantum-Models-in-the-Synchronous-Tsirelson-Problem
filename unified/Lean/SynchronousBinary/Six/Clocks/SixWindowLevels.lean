import SynchronousBinary.Six.Clocks.SixWindowTester

/-! The level estimates apply at every site of the *constructed* windows.
The central sites use a distance of order `m` from the common seam; only the
coarser band estimate is used on the far reflected auxiliary windows. -/
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Six.Word.AuxLayout.Realized
open Finset Real Front SynchronousBinary.Six.Path
open scoped Real Classical CStarAlgebra ComplexOrder
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] {l : I→ℕ} {r : J→ℕ} {m N : ℕ} {W : AlgebraicWord m N}
variable {C : Codes l r} {U : AuxLayout l r} {A : Atlas W C.S C.T} {i₀ : C.S} {j₀ : C.T} {B : FiniteModel} {F : Resolution C.S (Coeff B)} {E : Resolution C.T (Coeff B)} {δ : ℝ}
variable (R : Realized C U A i₀ j₀ B F E δ)
def middle : R.plan.windows := ⟨SpatialWindow.middle m (by have h := A.hm; omega),by rw [R.windows]; exact mem_insert_self _ _⟩
def left (i : I) : R.plan.windows := ⟨(U.left i).move (-160*(m^120:ℕ)),by rw [R.windows]; exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,by push_cast; rfl⟩))⟩
def right (j : J) : R.plan.windows := ⟨(U.right j).move (160*(m^120:ℕ)),by rw [R.windows]; exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,by push_cast; rfl⟩))⟩
abbrev exponent (w : R.plan.windows) (i : Fin (R.plan.gap R.ak w).len) := position A.K R.a (R.plan.site R.ak w i).val

lemma inside (w : R.plan.windows) (i : Fin (R.plan.gap R.ak w).len) :
    w.val.left<Atlas.coordinate (C.origin A.D) (R.exponent w i) ∧ Atlas.coordinate (C.origin A.D) (R.exponent w i)<w.val.right := by
  rw [R.plan.site_position]; have t := i.isLt.trans_eq (R.plan.gap_len R.ak w); omega

lemma near_middle (fit : U.Fits C m) (i : Fin (R.plan.gap R.ak R.middle).len) :
    A.nearBand 1 (2*m) (R.exponent R.middle i+1) := by
  have s := R.inside R.middle i; have size := fit.codes
  change 6-8*(m:ℤ)<(C.origin A.D:ℤ)-R.exponent R.middle i ∧ (C.origin A.D:ℤ)-R.exponent R.middle i<6+8*m at s
  dsimp only [Atlas.nearBand,Atlas.center]; norm_num; dsimp only [Codes.origin] at s; omega
lemma dist_middle (fit : U.Fits C m) (cut : A.c=C.cut A.D) (i : Fin (R.plan.gap R.ak R.middle).len) :
    R.exponent R.middle i+1≤8*A.c+20*m ∧ 8*A.c≤R.exponent R.middle i+1+20*m := by
  have s := R.inside R.middle i; have size := fit.codes
  change 6-8*(m:ℤ)<(C.origin A.D:ℤ)-R.exponent R.middle i ∧ (C.origin A.D:ℤ)-R.exponent R.middle i<6+8*m at s
  rw [cut]; dsimp only [Codes.cut]; dsimp only [Codes.origin] at s; omega
lemma near_left (fit : U.Fits C m) (j : I) (i : Fin (R.plan.gap R.ak (R.left j)).len) :
    A.nearBand 2 (2*m) (R.exponent (R.left j) i+1) := by
  have s := R.inside (R.left j) i; have b := fit.left j; have size := fit.codes; let p := R.exponent (R.left j) i
  change (U.left j).left+8*(-160*(m^120:ℕ):ℤ)<(C.origin A.D:ℤ)-p ∧ (C.origin A.D:ℤ)-p<(U.left j).right+8*(-160*(m^120:ℕ):ℤ) at s
  change 8*((A.D+160*m^120)-2*(2*m))≤p+1 ∧ p+1≤8*((A.D+160*m^120)+2*(2*m))+8; dsimp only [Codes.origin] at s; omega
lemma near_right (fit : U.Fits C m) (j : J) (i : Fin (R.plan.gap R.ak (R.right j)).len) :
    A.nearBand 0 (2*m) (R.exponent (R.right j) i+1) := by
  have s := R.inside (R.right j) i; have b := fit.right j; have size := fit.codes; have D : 800*m^120<A.D := A.leftLayout.large; let p := R.exponent (R.right j) i
  change (U.right j).left+8*(160*(m^120:ℕ):ℤ)<(C.origin A.D:ℤ)-p ∧ (C.origin A.D:ℤ)-p<(U.right j).right+8*(160*(m^120:ℕ):ℤ) at s
  change 8*((A.D-160*m^120)-2*(2*m))≤p+1 ∧ p+1≤8*((A.D-160*m^120)+2*(2*m))+8; dsimp only [Codes.origin] at s; omega

end SynchronousBinary.Six.Word.AuxLayout.Realized
