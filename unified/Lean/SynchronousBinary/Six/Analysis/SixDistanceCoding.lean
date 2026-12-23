import SynchronousBinary.Six.Analysis.SixNamedWindows

/-! Positive distances in the central residue classes are encoded by finite
sets of word shifts, with the correct orientation on both sides. The two
reflected complementary sites are respectively a further `1280*m^120`
physical sites left and right. -/
noncomputable section
namespace SynchronousBinary.Six.Word
open Finset Real
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

structure Codes (l : I→ℕ) (r : J→ℕ) where
  S : Finset ℕ
  T : Finset ℕ
  leftMax : ℕ
  rightMax : ℕ
  gL : ℕ
  gR : ℕ
  lpos : 0<gL
  rpos : 0<gR
  left : I ≃ S
  right : J ≃ T
  js : ∀ i∈S,i≤leftMax
  jt : ∀ j∈T,j≤rightMax
  decodeL : ∀ i,l i=8*(gL+leftMax-(left i).val)
  decodeR : ∀ j,r j=8*(gR+rightMax-(right j).val)-1

def Codes.gap {l : I→ℕ} {r : J→ℕ} (C : Codes l r) := C.gL+C.gR-1
def Codes.cut {l : I→ℕ} {r : J→ℕ} (C : Codes l r) (D : ℕ) := D+C.rightMax+1
def Codes.axis {l : I→ℕ} {r : J→ℕ} (C : Codes l r) (D : ℕ) := D+C.leftMax+C.cut D+C.gap
def Codes.origin {l : I→ℕ} {r : J→ℕ} (C : Codes l r) (D : ℕ) := 8*(D+C.rightMax+C.gR)+6

/-- Neighbouring residues differ by one physical site. Nonzero positions
with the same limiting distance must be made distinct before this step. -/
theorem codes_exist (l : I→ℕ) (r : J→ℕ) (linj : Function.Injective l) (rinj : Function.Injective r)
    (l0 : ∀ i,0<l i) (lr : ∀ i,l i%8=0) (rr : ∀ j,r j%8=7) : Nonempty (Codes l r) := by
  let a := fun i=>l i/8; let b := fun j=>r j/8+1
  obtain ⟨lo,_,low⟩ := exists_min_image univ a univ_nonempty; obtain ⟨hi,_,high⟩ := exists_max_image univ a univ_nonempty
  obtain ⟨lo',_,low'⟩ := exists_min_image univ b univ_nonempty; obtain ⟨hi',_,high'⟩ := exists_max_image univ b univ_nonempty
  let f := fun i=>a hi-a i; let g := fun j=>b hi'-b j
  have fi : Function.Injective f := by intro i j e; apply linj; have p := lr i; have q := lr j; have h := high i (mem_univ _); have h' := high j (mem_univ _); dsimp only [f,a] at *; omega
  have gi : Function.Injective g := by intro i j e; apply rinj; have p := rr i; have q := rr j; have h := high' i (mem_univ _); have h' := high' j (mem_univ _); dsimp only [g,b] at *; omega
  let S := univ.image f; let T := univ.image g
  let L : I ≃ S := Equiv.ofBijective (fun i=>⟨f i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩) ⟨fun _ _ e=>fi (congrArg Subtype.val e),by rintro ⟨t,h⟩; obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact ⟨i,rfl⟩⟩
  let R : J ≃ T := Equiv.ofBijective (fun j=>⟨g j,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩) ⟨fun _ _ e=>gi (congrArg Subtype.val e),by rintro ⟨t,h⟩; obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact ⟨j,rfl⟩⟩
  have lm := low hi (mem_univ _); have rm := low' hi' (mem_univ _)
  refine ⟨⟨S,T,a hi-a lo,b hi'-b lo',a lo,b lo',by have pos := l0 lo; have mod := lr lo; dsimp [a]; omega,by dsimp [b]; omega,L,R,?_,?_,?_,?_⟩⟩
  · intro v hv; obtain ⟨i,_,rfl⟩ := mem_image.mp hv; have h := low i (mem_univ _); dsimp [f]; omega
  · intro v hv; obtain ⟨j,_,rfl⟩ := mem_image.mp hv; have h := low' j (mem_univ _); dsimp [g]; omega
  · intro i; have upper := high i (mem_univ _); have v := lr i; change l i=8*(a lo+(a hi-a lo)-(a hi-a i)); dsimp only [a] at *; omega
  · intro j; have upper := high' j (mem_univ _); have v := rr j; change r j=8*(b lo'+(b hi'-b lo')-(b hi'-b j))-1; dsimp only [b] at *; omega

namespace Codes
variable {l : I→ℕ} {r : J→ℕ} (C : Codes l r)
lemma origin_mod (D : ℕ) : C.origin D%8=6 := by dsimp [origin]; omega
lemma central_coords (D : ℕ) (i : I) (j : J) :
    Atlas.coordinate (C.origin D) (8*(C.axis D-(D+(C.left i).val))+6)= -(l i:ℤ) ∧
    Atlas.coordinate (C.origin D) (8*(D+(C.right j).val)+7)=(r j:ℤ) := by
  have a := C.js _ (C.left i).property; have b := C.jt _ (C.right j).property; have ll := C.decodeL i; have rr := C.decodeR j; have lp := C.lpos; have rp := C.rpos
  dsimp only [Atlas.coordinate,origin,axis,cut,gap]; omega
lemma reflected_coords {D h : ℕ} (room : 160*h≤D) (i : I) (j : J) :
    Atlas.coordinate (C.origin D) (8*(C.axis D-(D-160*h+(C.left i).val))+6)= -(l i:ℤ)-1280*h ∧
    Atlas.coordinate (C.origin D) (8*(D-160*h+(C.right j).val)+7)=(r j:ℤ)+1280*h := by
  have a := C.js _ (C.left i).property; have b := C.jt _ (C.right j).property; have ll := C.decodeL i; have rr := C.decodeR j; have lp := C.lpos; have rp := C.rpos
  dsimp only [Atlas.coordinate,origin,axis,cut,gap]; omega
end Codes
end SynchronousBinary.Six.Word
