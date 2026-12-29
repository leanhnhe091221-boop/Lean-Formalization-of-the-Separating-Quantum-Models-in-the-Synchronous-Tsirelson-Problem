import SynchronousBinary.Tsirelson.AppendixAGenerator
import SynchronousBinary.Tsirelson.WordGeneratorSpectral

/-! The actual two coefficient arrays of (9.6), in a varying spectral
basis. Continuity requires only a continuous real choice of basis. -/
noncomputable section
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix Filter Topology
open SynchronousBinary.Tsirelson.Word
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {x : GapVector} {w : GapVector → Rigid.Weights n} {U : GapVector → Rigid.Mat n}

def arrayM (w : GapVector → Rigid.Weights n) (U : GapVector → Rigid.Mat n)
    (f : Option (Fin 8) → Rigid.Site n) (y : GapVector) : GapArray :=
  fun i j => Rotation.M (formAt w y) (U y) (f none) (f (some i)) (f (some j))

def arrayR (w : GapVector → Rigid.Weights n) (U : GapVector → Rigid.Mat n)
    (f : Option (Fin 8) → Rigid.Site n) (y : GapVector) : GapArray :=
  fun i j => Rotation.R (formAt w y) (U y) (f none) (f (some i)) (f (some j))

theorem rot_continuous (hU : ContinuousAt U x) (a b : Rigid.Site n) :
    ContinuousAt (fun y => Rotation.rot (U y) a b) x := by
  apply matrix_at
  intro i j
  simp only [Rotation.rot_apply]
  exact (entry_at hU i a).mul (entry_at hU j b)

theorem arrays_continuous (f : Option (Fin 8) → Rigid.Site n)
    (h : ∀ᶠ y in 𝓝 x, Matches (w y) (pad8 y)) (hU : ContinuousAt U x) :
    ContinuousAt (arrayM w U f) x ∧ ContinuousAt (arrayR w U f) x := by
  have hw := weight_continuous h
  have B (a b c d) := hw.form (rot_continuous hU a b) (rot_continuous hU c d)
  have H (a b) : ContinuousAt (fun y => Rotation.H (formAt w y) (U y) a b) x :=
    ((B a a b b).add (B b b a a)).div_const 2
  have N (a b) : ContinuousAt (fun y => Rotation.N (formAt w y) (U y) a b) x :=
    ((B a b b a).add (B b a a b)).div_const 2
  constructor
  · apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    simp only [arrayM,Rotation.M]
    apply ContinuousAt.sub
    · exact (((H _ _).sub (H _ _)).sub (H _ _)).add (H _ _)
    · split
      · exact continuousAt_const.mul (N _ _)
      · exact continuousAt_const
  · apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    simp only [arrayR,Rotation.R]
    split
    · exact continuousAt_const
    · exact ((N _ _).sub (N _ _)).sub (N _ _)

theorem arrays_near (f : Option (Fin 8) → Rigid.Site n)
    (h : ∀ᶠ y in 𝓝 x, Matches (w y) (pad8 y))
    (hU : ∀ᶠ y in 𝓝 x, ContinuousAt U y) :
    ∀ᶠ y in 𝓝 x, ContinuousAt (arrayM w U f) y ∧ ContinuousAt (arrayR w U f) y :=
  (h.eventually_nhds.and hU).mono fun _ hy => arrays_continuous f hy.1 hy.2

end SynchronousBinary.Tsirelson.AppendixA
