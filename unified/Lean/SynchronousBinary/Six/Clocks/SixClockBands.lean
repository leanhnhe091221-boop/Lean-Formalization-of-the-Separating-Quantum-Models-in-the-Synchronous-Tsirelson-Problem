import SynchronousBinary.Six.Analysis.SixLevelScales

/-! Actual omission sets in round coordinates. Three narrow clusters are
separated by `160*m^120` rounds. This width is chosen to contain the whole
central and both auxiliary groups, but still leaves a complete relaxation
run immediately before each group. -/
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Six.Word
open Finset Real
open scoped Classical

def Clustered (D h w : ℕ) (v : ℕ) :=
  (D≤v+160*h+w ∧ v+160*h≤D+w) ∨ (D≤v+w ∧ v≤D+w) ∨ (D+160*h≤v+w ∧ v≤D+160*h+w)

def holesFor (D h w origin : ℕ) (windows : Finset SpatialWindow) :=
  Atlas.omitWindows (D+160*h+w+1) origin windows

def WindowsFit (D h w origin : ℕ) (windows : Finset SpatialWindow) :=
  ∀ v : ℕ,(∃ b∈windows,b.left<Atlas.coordinate origin (8*v) ∧ Atlas.coordinate origin (8*v)<b.right) → Clustered D h w v

lemma holes_span {D h w origin : ℕ} {wins : Finset SpatialWindow} (fit : WindowsFit D h w origin wins) (room : 160*h+w≤D) :
    ∀ q∈holesFor D h w origin wins,D-160*h-w≤q ∧ q≤D+160*h+w := by
  intro q hq; have mem := (mem_filter.mp hq).2; have h := fit q mem; dsimp [Clustered] at h; rcases h with h|h|h <;> omega

lemma short_holes {Wm N : ℕ} (W : AlgebraicWord Wm N) (w origin : ℕ) (wins : Finset SpatialWindow)
    (fit : WindowsFit (2*W.n) (Wm^120) w origin wins) (width : w≤Wm^120) :
    (∃ t : ℕ,∀ v∈holesFor (2*W.n) (Wm^120) w origin wins,t≤v ∧ v≤t+W.n) ∧
    ∀ u : ℕ,2*W.n+160*Wm^120+w<u → holesFor (2*W.n) (Wm^120) w origin wins⊆range u := by
  have big := (le_max_right N (10*(40*Wm^120))).trans_lt W.degree_large; have size : 400*Wm^120<W.n := by omega
  have span := holes_span fit (by omega : 160*Wm^120+w≤2*W.n)
  exact ⟨⟨2*W.n-160*Wm^120-w,fun v hv=>by have e := span v hv; omega⟩,fun u hu v hv=>mem_range.mpr ((span v hv).2.trans_lt hu)⟩

namespace Atlas
variable {m N : ℕ} {W : AlgebraicWord m N} {S T : Finset ℕ} (A : Atlas W S T)
def center (g : Fin 3) := if g=0 then A.D-160*m^120 else if g=1 then A.D else A.D+160*m^120

/-- Geometry of the three masked bands. The packing radius is measured in
rounds; it may grow with the code parameter. -/
structure Bands (w : ℕ) : Prop where
  positive : 0<w
  narrow : 4*w≤m^120
  span : A.axis≤2*A.D+w
  late : A.D+170*m^120<A.u
  holes : ∀ v∈A.holes,Clustered A.D (m^120) w v

lemma band_frames {w : ℕ} (b : A.Bands w) (g : Fin 3) :
    2*w+m^120≤A.center g ∧ A.center g+2*w≤A.k := by
  have D : A.D=2*W.n := rfl; have big : 800*m^120<A.D := A.leftLayout.large
  have uk : A.u+A.H≤A.k := A.period; have gap := b.late; have narrow := b.narrow
  dsimp [center]; split_ifs <;> omega

theorem quiet_run {w : ℕ} (b : A.Bands w) (g : Fin 3) (i : S) (j : T) : ∀ t<m^120,
    roundWeight (A.sched i j) W.gamma (A.center g-2*w-m^120+t)=1 := by
  let h := m^120; have big : 800*h<A.D := A.leftLayout.large; have eqD : A.D=2*W.n := rfl
  have dlo := A.leftBound; have ru := A.rightBound; have gap := b.late; have narrow := b.narrow; have wp := b.positive; have cap := b.span
  have uk : A.u+A.H≤A.k := A.period
  have il := A.leftLayout.labels i.val i.property; have jl := A.rightLayout.labels j.val j.property
  intro t th; let q := A.center g-2*w-h+t
  have frame := A.band_frames b g; change 2*w+h≤A.center g ∧ _ at frame
  have lo : A.center g≤q+2*w+h ∧ q+2*w<A.center g := by dsimp [q]; omega
  have ho : q∉A.holes := by intro hh; have ch := b.holes q hh; dsimp [Clustered] at ch; dsimp [center] at lo; split_ifs at lo <;> rcases ch with c|c|c <;> omega
  have early : q<A.u := by dsimp [center] at lo; split_ifs at lo <;> omega
  have base : q∈A.mask := mem_sdiff.mpr ⟨mem_range.mpr (by omega),ho⟩
  have np : q∉A.pulse := by intro hp; obtain ⟨v,_,ev⟩ := mem_slide.mp hp; omega
  apply A.mask_round base _ _ np
  · fin_cases g
    · change A.D-160*h≤q+2*w+h ∧ q+2*w<A.D-160*h at lo
      exact fun mem=>(A.aux_right_digits (q:=q) (by omega) (by omega) i j).2 ((packed_bit (A.sched i j) (6:Fin 8) q).mpr mem)
    · change A.D≤q+2*w+h ∧ q+2*w<A.D at lo
      have loc := A.central_digits (q:=q) (by omega) (by omega) (by omega) i j
      intro mem; have e := loc.2.mp ((packed_bit (A.sched i j) (6:Fin 8) q).mpr mem); omega
    · change A.D+160*h≤q+2*w+h ∧ q+2*w<A.D+160*h at lo
      have loc := A.aux_left_digits (q:=q) (by omega) (by omega) (by omega) i j
      intro mem; obtain ⟨v,hv,ev,_⟩ := loc.1.mp ((packed_bit (A.sched i j) (6:Fin 8) q).mpr mem); have lt := A.leftLayout.labels v hv; omega
  · fin_cases g
    · change A.D-160*h≤q+2*w+h ∧ q+2*w<A.D-160*h at lo
      have loc := A.aux_right_digits (q:=q) (by omega) (by omega) i j
      intro mem; obtain ⟨v,hv,ev,_⟩ := loc.1.mp ((packed_bit (A.sched i j) (7:Fin 8) q).mpr mem)
      change q=A.D-160*h+v at ev; exact (Nat.not_lt_of_ge (by omega : A.D-160*h≤q)) (by omega)
    · change A.D≤q+2*w+h ∧ q+2*w<A.D at lo
      have loc := A.central_digits (q:=q) (by omega) (by omega) (by omega) i j
      intro mem; have e := loc.1.mp ((packed_bit (A.sched i j) (7:Fin 8) q).mpr mem); omega
    · change A.D+160*h≤q+2*w+h ∧ q+2*w<A.D+160*h at lo
      exact fun mem=>(A.aux_left_digits (q:=q) (by omega) (by omega) (by omega) i j).2 ((packed_bit (A.sched i j) (7:Fin 8) q).mpr mem)

end Atlas
end SynchronousBinary.Six.Word
