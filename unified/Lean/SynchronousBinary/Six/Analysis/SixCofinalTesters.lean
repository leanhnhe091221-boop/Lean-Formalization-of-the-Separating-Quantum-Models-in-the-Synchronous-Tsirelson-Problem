import SynchronousBinary.Six.Geometry.SixActualAuxScores

/-! A cofinal sequence of actual testers for fixed integer distances, and
the central wall exhaustion in the indices of those very same testers. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Six.Word.AuxLayout
open Finset Filter Real Front SynchronousBinary.Six.Path BlockTrace ClockIntegral
open scoped Topology Real Classical CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] {l : I→ℕ} {r : J→ℕ}

structure Frame (C : Codes l r) (U : AuxLayout l r) (i₀ : C.S) (j₀ : C.T) (B : FiniteModel) (F : Resolution C.S (Coeff B)) (E : Resolution C.T (Coeff B)) where
  m : ℕ
  N : ℕ
  W : AlgebraicWord m N
  A : Atlas W C.S C.T
  fit : U.Fits C m
  axis : A.axis=C.axis A.D
  cut : A.c=C.cut A.D
  bands : A.Bands (2*m)
  R : Realized C U A i₀ j₀ B F E (1/(m:ℝ))

lemma exists_frames (eq : qa (Fin 6)=qc (Fin 6)) (C : Codes l r) (U : AuxLayout l r) (i₀ : C.S) (j₀ : C.T)
    (B : FiniteModel) (F : Resolution C.S (Coeff B)) (E : Resolution C.T (Coeff B)) :
    ∃ f : ℕ→Frame C U i₀ j₀ B F E,Tendsto (fun n=>(f n).m) atTop atTop := by
  let v (w : SpatialWindow) := w.left.natAbs+w.right.natAbs
  let L := ∑ i,v (U.left i); let R := ∑ j,v (U.right j)
  let m₀ := 8*(C.leftMax+C.rightMax+C.gL+C.gR+4)+L+R+2*max C.S.card C.T.card+2
  have atScale (n : ℕ) : ∃ f : Frame C U i₀ j₀ B F E,f.m=n+m₀ := by
    let m := n+m₀; have lb : 2≤m := by dsimp [m,m₀]; omega
    have sz : 2*max C.S.card C.T.card+2≤m := by dsimp [m,m₀]; omega
    have fit : U.Fits C m := by
      constructor
      · dsimp [m,m₀]; omega
      · intro i; have a : v (U.left i)≤L := single_le_sum (f:=fun i=>v (U.left i)) (fun _ _=>Nat.zero_le _) (mem_univ i)
        dsimp only [v] at a; dsimp only [m,m₀]; omega
      · intro j; have a : v (U.right j)≤R := single_le_sum (f:=fun j=>v (U.right j)) (fun _ _=>Nat.zero_le _) (mem_univ j)
        dsimp only [v] at a; dsimp only [m,m₀]; omega
    obtain ⟨W,A,_,_,_,cut,axis,bands,test⟩ := window_tester eq U C i₀ j₀ lb fit sz 0 0
    have mp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
    obtain ⟨R⟩ := test B F E (1/(m:ℝ)) (by positivity)
    exact ⟨⟨m,_,W,A,fit,axis,cut,bands,R⟩,rfl⟩
  choose f hf using atScale; exact ⟨f,tendsto_atTop_mono (f:=id) (fun n=>by rw [hf]; exact Nat.le_add_right ..) tendsto_id⟩

namespace Frame
variable {C : Codes l r} {U : AuxLayout l r} {i₀ : C.S} {j₀ : C.T} {B : FiniteModel} {F : Resolution C.S (Coeff B)} {E : Resolution C.T (Coeff B)}
variable (f : Frame C U i₀ j₀ B F E)

def len := (f.R.plan.gap f.R.ak f.R.middle).len
def sites := locations (f.R.midL f.fit) (f.R.midR f.fit)
omit [Nonempty I] [Nonempty J] in
lemma len_eq : f.len=16*f.m-1 := by rw [len,f.R.plan.gap_len]; change (6+8*(f.m:ℤ)-(6-8*f.m)-1).toNat=_; omega
lemma coords (k : Bool) (i : Sides I J k) : ((f.sites k i).val:ℤ)=8*(f.m:ℤ)-7+offsets l r k i := by
  have flags := f.R.central_flags f.fit
  cases k
  · have bounds := (flags i (C.right.symm j₀)).1; change 6-8*(f.m:ℤ)< -(l i:ℤ) ∧ _ at bounds
    change (↑((-(l i:ℤ)-(6-8*(f.m:ℤ))-1).toNat):ℤ)=_; simp only [offsets]; omega
  · have bounds := (flags (C.left.symm i₀) i).2; change 6-8*(f.m:ℤ)<(r i:ℤ) ∧ _ at bounds
    change (↑(((r i:ℤ)-(6-8*(f.m:ℤ))-1).toNat):ℤ)=_; simp only [offsets]; omega

variable (seq : ℕ→Frame C U i₀ j₀ B F E) (top : Tendsto (fun n=>(seq n).m) atTop atTop)
def expanding : Expanding (Sides I J) (offsets l r) where
  m n := (seq n).len
  pos n := by rw [(seq n).len_eq]; have h := (seq n).A.hm; omega
  site n := (seq n).sites
  origin n := 8*((seq n).m:ℤ)-7
  coord n := (seq n).coords
  disjoint := by intro n k t h i j; cases k <;> cases t <;> first | exact (h rfl).elim | exact (seq n).R.opposite (seq n).fit i j | exact ((seq n).R.opposite (seq n).fit j i).symm
  left := by
    intro k i; rw [tendsto_atTop]; intro b; filter_upwards [top.eventually_ge_atTop (b+(offsets l r k i).natAbs+8)] with n hn
    have e := (seq n).coords k i; omega
  right := by
    intro k i; rw [tendsto_atTop]; intro b; filter_upwards [top.eventually_ge_atTop (b+(offsets l r k i).natAbs+8)] with n hn
    have e := (seq n).coords k i; have len := (seq n).len_eq; omega
end Frame
end SynchronousBinary.Six.Word.AuxLayout
