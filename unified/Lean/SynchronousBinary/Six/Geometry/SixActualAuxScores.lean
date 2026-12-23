import SynchronousBinary.Six.Geometry.SixActualCentralMatrix

/-! Exact values of both families of auxiliary windows in the encoded
period. The translation by `1280h` cancels in the two unshifted distances
and their scalar wall scores. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word.AuxLayout.Realized
open Finset Matrix Real Front SynchronousBinary.Six.Path BlockTrace Sectors Walls
open scoped Real Classical CStarAlgebra ComplexOrder
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] {l : I→ℕ} {r : J→ℕ} {m N : ℕ} {W : AlgebraicWord m N}
variable {C : Codes l r} {U : AuxLayout l r} {A : Atlas W C.S C.T} {i₀ : C.S} {j₀ : C.T} {B : FiniteModel} {F : Resolution C.S (Coeff B)} {E : Resolution C.T (Coeff B)} {δ : ℝ}
variable (R : Realized C U A i₀ j₀ B F E δ)
variable {D : Type} [CStarAlgebra D] [Nontrivial D] [PartialOrder D] [StarOrderedRing D] (L : Resolution C.S D) (V : Resolution C.T D)

def auxValue (θ : ℝ) (p q : ℕ) (t : ℝ) := wall p θ+wall q θ+(wall (p+q) θ-wall p θ-wall q θ)*t
private lemma aux_at (τ : D →ₚ[ℂ] ℂ) (one : τ 1=1) (θ : ℝ) (w : R.plan.windows) {x : ℤ} (l0 : w.val.left<x) (r0 : x<w.val.right) (P : D) (pr : IsStarProjection P)
    (keep : ∀ j,(A.actualSite i₀ j₀ L V R.ak R.mp R.bounds (R.plan.site R.ak w j)).keep=if R.xcoord w j=x then P else 1) :
    R.constScore L V (realPartTrace τ.toLinearMap) θ w=auxValue θ (x-w.val.left).toNat (w.val.right-x).toNat (τ P).re := by
  let k := R.markedSite w x l0 r0; let n := (R.plan.gap R.ak w).len; let s := fun j=>A.actualSite i₀ j₀ L V R.ak R.mp R.bounds (R.plan.site R.ak w j)
  have id : Matrix.diagonal (fun j=>(s j).keep)=Matrix.diagonal (fun j=>if j=k then P else 1) := by apply congrArg Matrix.diagonal; funext j; rw [keep]; simp only [R.marked_iff w x l0 r0]; rfl
  have mat : block (constantPath s θ)=block (Matrix.diagonal (fun j=>if j=k then P else 1))*free D n θ*block (Matrix.diagonal (fun j=>if j=k then P else 1)) := by rw [free_compress,id]
  have iL : k.val+1=(x-w.val.left).toNat := by change (x-w.val.left-1).toNat+1=_; omega
  have width : n=(w.val.right-w.val.left-1).toNat := R.plan.gap_len R.ak w
  have iR : n-k.val=(w.val.right-x).toNat := by rw [width]; change _-(x-w.val.left-1).toNat=_; omega
  have full : n+1=(x-w.val.left).toNat+(w.val.right-x).toNat := by omega
  have v := auxiliary_score τ one pr k θ; change arrayScore _ (entries (_*free D n θ*_))=_ at v
  rw [←mat] at v; change R.constScore L V (realPartTrace τ.toLinearMap) θ w=wall (k.val+1) θ+wall (n-k.val) θ+(wall (n+1) θ-wall (k.val+1) θ-wall (n-k.val) θ)*(τ P).re at v
  simpa only [iL,iR,full,auxValue] using v

theorem left_score (fit : U.Fits C m) (bands : A.Bands (2*m)) (axis : A.axis=C.axis A.D) (cut : A.c=C.cut A.D) (τ : D →ₚ[ℂ] ℂ) (one : τ 1=1) (θ : ℝ) (k : I) :
    R.constScore L V (realPartTrace τ.toLinearMap) θ (R.left k)=auxValue θ (-(l k:ℤ)-(U.left k).left).toNat ((U.left k).right+(l k:ℤ)).toNat (τ (L.proj (C.left k))).re := by
  let x := -(l k:ℤ)-1280*(m^120:ℕ); have h := U.left_inside k
  have lo : (R.left k).val.left<x := by dsimp [left,SpatialWindow.move,x]; omega
  have hi : x<(R.left k).val.right := by dsimp [left,SpatialWindow.move,x]; omega
  have e := R.aux_at L V τ one θ (R.left k) lo hi _ (L.isProj (C.left k)) (R.left_keep L V fit bands axis cut k)
  refine e.trans ?_; congr 2 <;> dsimp [left,SpatialWindow.move,x] <;> ring

theorem right_score (fit : U.Fits C m) (bands : A.Bands (2*m)) (axis : A.axis=C.axis A.D) (cut : A.c=C.cut A.D) (τ : D →ₚ[ℂ] ℂ) (one : τ 1=1) (θ : ℝ) (k : J) :
    R.constScore L V (realPartTrace τ.toLinearMap) θ (R.right k)=auxValue θ ((r k:ℤ)-(U.right k).left).toNat ((U.right k).right-(r k:ℤ)).toNat (τ (V.proj (C.right k))).re := by
  let x := (r k:ℤ)+1280*(m^120:ℕ); have h := U.right_inside k
  have lo : (R.right k).val.left<x := by dsimp [right,SpatialWindow.move,x]; omega
  have hi : x<(R.right k).val.right := by dsimp [right,SpatialWindow.move,x]; omega
  have e := R.aux_at L V τ one θ (R.right k) lo hi _ (V.isProj (C.right k)) (R.right_keep L V fit bands axis cut k)
  refine e.trans ?_; congr 2 <;> dsimp [right,SpatialWindow.move,x] <;> ring

end SynchronousBinary.Six.Word.AuxLayout.Realized
