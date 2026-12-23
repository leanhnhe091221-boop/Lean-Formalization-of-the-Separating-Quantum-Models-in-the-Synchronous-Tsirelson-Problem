import SynchronousBinary.Six.Clocks.SixWindowProjections

/-! Converting the keeps read from the code into the constant matrices of
the central and auxiliary trace lemmas, with actual finite window indices. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
noncomputable section
namespace SynchronousBinary.Six
open Finset Matrix Real
open scoped Real CStarAlgebra ComplexOrder Classical

def Resolution.relabel {I J : Type} [Fintype I] [Fintype J] {A : Type} [CStarAlgebra A] (F : Resolution J A) (e : I≃J) : Resolution I A :=
  ⟨⟨fun i=>F.proj (e i),fun i=>F.idem _,fun i j ne=>F.orth _ _ (fun h=>ne (e.injective h)),(e.sum_comp F.proj).trans F.total⟩,fun i=>F.selfAdjoint _⟩

namespace Path.BlockTrace
open Walls Sectors
lemma free_field {D : Type} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] (m : ℕ) (θ : ℝ) :
    free D m θ=block ((-2*cos θ) • (1:Matrix (Fin m) (Fin m) D)+(upper (fun _=>(1:D))+star (upper (fun _=>(1:D))))) := by
  let φ := scalarAmp D m
  have e : φ (up m)=block (upper (fun _=>(1:D))) := by apply CStarMatrix.ext; intro i j; change algebraMap ℂ D (if i.val+1=j.val then 1 else 0)=if i.val+1=j.val then 1 else 0; split_ifs <;> simp
  change φ (up m+star (up m)-((2*cos θ:ℝ):ℂ) • 1)=_; rw [map_sub,map_add,map_star,map_smul,map_one,e,Complex.coe_smul]
  change _=(-2*cos θ) • (1:Block (Fin m) D)+(block (upper (fun _=>(1:D)))+star (block (upper (fun _=>(1:D))))); rw [neg_mul,neg_smul]; abel

lemma free_compress {D : Type} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] {m : ℕ} (s : Fin m→SiteData (1:D)) (θ : ℝ) :
    block (constantPath s θ)=block (Matrix.diagonal (fun i=>(s i).keep))*free D m θ*block (Matrix.diagonal (fun i=>(s i).keep)) := by rw [free_field]; rfl

end Path.BlockTrace
namespace Word.AuxLayout.Realized
open Front SynchronousBinary.Six.Path BlockTrace LogTrace Sectors
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] {l : I→ℕ} {r : J→ℕ} {m N : ℕ} {W : AlgebraicWord m N}
variable {C : Codes l r} {U : AuxLayout l r} {A : Atlas W C.S C.T} {i₀ : C.S} {j₀ : C.T} {B : FiniteModel} {F : Resolution C.S (Coeff B)} {E : Resolution C.T (Coeff B)} {δ : ℝ}
variable (R : Realized C U A i₀ j₀ B F E δ)

def markedSite (w : R.plan.windows) (x : ℤ) (lo : w.val.left<x) (hi : x<w.val.right) : Fin (R.plan.gap R.ak w).len :=
  ⟨(x-w.val.left-1).toNat,by rw [R.plan.gap_len]; omega⟩
lemma marked_iff (w : R.plan.windows) (x : ℤ) (lo : w.val.left<x) (hi : x<w.val.right) (n : Fin (R.plan.gap R.ak w).len) :
    R.xcoord w n=x ↔ n=R.markedSite w x lo hi := by
  change Atlas.coordinate _ (position _ _ _) = x ↔ _; rw [R.plan.site_position]; rw [Fin.ext_iff]; change _ ↔ n.val=(x-w.val.left-1).toNat; omega
lemma central_flags (fit : U.Fits C m) (i : I) (j : J) :
    (R.middle.val.left< -(l i:ℤ) ∧ -(l i:ℤ)<R.middle.val.right) ∧ (R.middle.val.left<(r j:ℤ) ∧ (r j:ℤ)<R.middle.val.right) := by
  have a := C.decodeL i; have b := C.decodeR j; have si := C.js _ (C.left i).property; have sj := C.jt _ (C.right j).property; have f := fit.codes; have h := A.hm
  change (6-8*(m:ℤ)< -(l i:ℤ) ∧ -(l i:ℤ)<6+8*m) ∧ (6-8*(m:ℤ)<(r j:ℤ) ∧ (r j:ℤ)<6+8*m); omega

def midL (fit : U.Fits C m) (i : I) := R.markedSite R.middle (-(l i:ℤ)) (R.central_flags fit i (C.right.symm j₀)).1.1 (R.central_flags fit i (C.right.symm j₀)).1.2
def midR (fit : U.Fits C m) (j : J) := R.markedSite R.middle (r j:ℤ) (R.central_flags fit (C.left.symm i₀) j).2.1 (R.central_flags fit (C.left.symm i₀) j).2.2
lemma opposite (fit : U.Fits C m) (i : I) (j : J) : R.midL fit i≠R.midR fit j := by
  intro e; have a := congrArg Fin.val e; have p := R.central_flags fit i j; have ld := C.decodeL i; have rd := C.decodeR j; have gl := C.lpos; have gr := C.rpos; have le := C.js _ (C.left i).property; have re := C.jt _ (C.right j).property
  change (-(l i:ℤ)-R.middle.val.left-1).toNat=((r j:ℤ)-R.middle.val.left-1).toNat at a; omega

variable {D : Type} [CStarAlgebra D] [Nontrivial D] [PartialOrder D] [StarOrderedRing D] (L : Resolution C.S D) (V : Resolution C.T D)
lemma central_matrix (fit : U.Fits C m) (bands : A.Bands (2*m)) (axis : A.axis=C.axis A.D) (cut : A.c=C.cut A.D) (θ : ℝ) :
    let n := (R.plan.gap R.ak R.middle).len; let s := fun j=>A.actualSite i₀ j₀ L V R.ak R.mp R.bounds (R.plan.site R.ak R.middle j)
    block (constantPath s θ)=remove (block (delProj (twins (L.relabel C.left) (V.relabel C.right)) (locations (R.midL fit) (R.midR fit)))) (free D n θ) := by
  let L' := L.relabel C.left; let V' := V.relabel C.right; let s := fun j=>A.actualSite i₀ j₀ L V R.ak R.mp R.bounds (R.plan.site R.ak R.middle j)
  obtain ⟨parts,orth,pl,pr⟩ := joint_deletions L' V' (R.midL fit) (R.midR fit) (R.opposite fit)
  change block (constantPath s θ)=remove (block (delProj (twins L' V') (locations (R.midL fit) (R.midR fit)))) _; rw [free_compress,remove,parts]; suffices e : block (Matrix.diagonal (fun j=>(s j).keep))=1-(block (delProj (singleLabels L') (oneLocation (R.midL fit)))+block (delProj (singleLabels V') (oneLocation (R.midR fit)))) by rw [e]
  apply CStarMatrix.ext; intro i j; change (Matrix.diagonal (fun j=>(s j).keep)) i j=(1:Matrix _ _ D) i j-(delProj (singleLabels L') (oneLocation (R.midL fit)) i j+delProj (singleLabels V') (oneLocation (R.midR fit)) i j)
  rw [Matrix.diagonal_apply,Matrix.one_apply,single_proj_entries,single_proj_entries]; by_cases e : i=j
  · subst j; simp only [if_true,eq_self]; change (s i).keep=_; rw [show (s i).keep=_ from R.middle_keep L V fit bands axis cut i]; congr 2
    · apply sum_congr rfl; intro k _; have iff := R.marked_iff R.middle (-(l k:ℤ)) (R.central_flags fit k (C.right.symm j₀)).1.1 (R.central_flags fit k (C.right.symm j₀)).1.2 i; change (R.xcoord R.middle i= -(l k:ℤ) ↔ i=R.midL fit k) at iff; simp only [iff]; by_cases e : i=R.midL fit k <;> simp [e,eq_comm,L',Resolution.relabel]
    · apply sum_congr rfl; intro k _; have iff := R.marked_iff R.middle (r k:ℤ) (R.central_flags fit (C.left.symm i₀) k).2.1 (R.central_flags fit (C.left.symm i₀) k).2.2 i; change (R.xcoord R.middle i=(r k:ℤ) ↔ i=R.midR fit k) at iff; simp only [iff]; by_cases e : i=R.midR fit k <;> simp [e,eq_comm,V',Resolution.relabel]
  · simp [e]

end Word.AuxLayout.Realized
end SynchronousBinary.Six
