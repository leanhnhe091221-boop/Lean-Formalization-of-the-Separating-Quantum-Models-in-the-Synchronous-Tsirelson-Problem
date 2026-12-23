import SynchronousBinary.Six.Analysis.SixDistanceCoding

/-! Concrete central and auxiliary window families. The finite tester chooses
its polynomial before the holes, and its period after the holes; none of
the omission choices here depends on the subsequently recovered period or
on the label traces. -/
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Six.Word
open Real Finset
open scoped Classical MatrixOrder ComplexOrder CStarAlgebra Matrix.Norms.L2Operator
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- The auxiliary intervals *relative to their own cluster*, before the
reflection translates them by `±1280h`. -/
structure AuxLayout (l : I→ℕ) (r : J→ℕ) where
  left : I→SpatialWindow
  right : J→SpatialWindow
  left_inside : ∀ i,(left i).left< -(l i:ℤ) ∧ -(l i:ℤ)<(left i).right
  right_inside : ∀ j,(right j).left<(r j:ℤ) ∧ (r j:ℤ)<(right j).right
  left_sep : ∀ i j,i≠j → (left i).right≤(left j).left ∨ (left j).right≤(left i).left
  right_sep : ∀ i j,i≠j → (right i).right≤(right j).left ∨ (right j).right≤(right i).left
  left_long : ∀ i,8<(left i).right-(left i).left
  right_long : ∀ j,8<(right j).right-(right j).left

namespace SpatialWindow
def move (w : SpatialWindow) (t : ℤ) : SpatialWindow := ⟨w.left+8*t,w.right+8*t,by have := w.proper; omega,by have := w.maskLeft; omega,by have := w.maskRight; omega⟩
def middle (m : ℕ) (hm : 0<m) : SpatialWindow := ⟨6-8*(m:ℤ),6+8*m,by omega,by omega,by omega⟩
end SpatialWindow

namespace AuxLayout
variable {l : I→ℕ} {r : J→ℕ} (U : AuxLayout l r)
def windows (m h : ℕ) (hm : 0<m) := insert (SpatialWindow.middle m hm) ((univ.image (fun i=>(U.left i).move (-160*(h:ℤ))))∪(univ.image (fun j=>(U.right j).move (160*(h:ℤ)))))
lemma cases_window {m h : ℕ} {hm : 0<m} {v : SpatialWindow} (mem : v∈U.windows m h hm) :
    v=SpatialWindow.middle m hm ∨ (∃ i,v=(U.left i).move (-160*(h:ℤ))) ∨ (∃ j,v=(U.right j).move (160*(h:ℤ))) := by simpa only [windows,mem_insert,mem_union,mem_image,mem_univ,true_and,eq_comm] using mem

structure Fits (C : Codes l r) (m : ℕ) : Prop where
  codes : 8*(C.leftMax+C.rightMax+C.gL+C.gR+4)≤m
  left : ∀ i, -(m:ℤ)≤(U.left i).left ∧ (U.left i).right≤m
  right : ∀ j, -(m:ℤ)≤(U.right j).left ∧ (U.right j).right≤m

lemma possible {C : Codes l r} {m D h : ℕ} (hm : 2≤m) (big : 800*h<D) (narrow : 8*m≤h) (fit : U.Fits C m) :
    let w := 2*m; let ws := U.windows m h (show 0<m by omega); let o := C.origin D
    WindowsFit D h w o ws ∧ (∀ v∈ws,0≤(o:ℤ)-v.right ∧ (o:ℤ)-v.left<8*(C.axis D+D+5)) ∧
      (∀ v∈ws,∀ u∈ws,v≠u → v.right≤u.left ∨ u.right≤v.left) ∧ (∀ v∈ws,8<v.right-v.left) := by
  have small := fit.codes; have gl := C.lpos; have gr := C.rpos
  let ws := U.windows m h (by omega)
  let o := C.origin D
  have bounds (v) (hv : v∈ws) : (-1280*(h:ℤ)-m≤v.left ∧ v.right≤ -(1280*(h:ℤ))+m) ∨ (v.left=6-8*(m:ℤ) ∧ v.right=6+8*(m:ℤ)) ∨ (1280*(h:ℤ)-m≤v.left ∧ v.right≤1280*(h:ℤ)+m) := by
    rcases U.cases_window hv with c|⟨i,c⟩|⟨j,c⟩
    · right; left; subst v; exact ⟨rfl,rfl⟩
    · left; have x := fit.left i; subst v; dsimp [SpatialWindow.move]; omega
    · right; right; have x := fit.right j; subst v; dsimp [SpatialWindow.move]; omega
  dsimp only; refine ⟨?_,?_,?_,?_⟩
  · intro q hit; obtain ⟨v,hv,p⟩ := hit; have b := bounds v hv; dsimp [Atlas.coordinate,Codes.origin] at p; dsimp [Clustered]; rcases b with b|b|b <;> omega
  · intro v hv; have b := bounds v hv; dsimp [Codes.origin,Codes.axis,Codes.cut,Codes.gap]; rcases b with b|b|b <;> omega
  · intro v hv u hu ne; rcases U.cases_window hv with a|⟨i,a⟩|⟨j,a⟩ <;> rcases U.cases_window hu with b|⟨x,b⟩|⟨y,b⟩ <;> subst v <;> subst u
    · exact False.elim (ne rfl)
    · have e := fit.left x; dsimp [SpatialWindow.move,SpatialWindow.middle]; omega
    · have e := fit.right y; dsimp [SpatialWindow.move,SpatialWindow.middle]; omega
    · have e := fit.left i; dsimp [SpatialWindow.move,SpatialWindow.middle]; omega
    · have s := U.left_sep i x (fun e=>ne (e ▸ rfl)); dsimp [SpatialWindow.move]; omega
    · have e := fit.left i; have f := fit.right y; dsimp [SpatialWindow.move]; omega
    · have e := fit.right j; dsimp [SpatialWindow.move,SpatialWindow.middle]; omega
    · have e := fit.right j; have f := fit.left x; dsimp [SpatialWindow.move]; omega
    · have s := U.right_sep j y (fun e=>ne (e ▸ rfl)); dsimp [SpatialWindow.move]; omega
  · intro v hv; rcases U.cases_window hv with a|⟨i,a⟩|⟨j,a⟩ <;> subst v
    · dsimp [SpatialWindow.middle]; omega
    · have e := U.left_long i; dsimp [SpatialWindow.move]; omega
    · have e := U.right_long j; dsimp [SpatialWindow.move]; omega

end AuxLayout
end SynchronousBinary.Six.Word
