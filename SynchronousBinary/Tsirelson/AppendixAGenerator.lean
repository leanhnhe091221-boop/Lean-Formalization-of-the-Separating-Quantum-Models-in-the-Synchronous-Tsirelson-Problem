import SynchronousBinary.Tsirelson.AppendixAContinuity
import SynchronousBinary.Tsirelson.WordBilinear

/-! Continuity of the bilinear form before polarization in §9.2,
including simultaneous variation of all the field coefficients and
the four symmetry generators. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix Filter Topology Physical Response
open SynchronousBinary.Tsirelson.Word
open SynchronousBinary.Tsirelson.Word.Generator
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {x : GapVector} {q : GapVector → Rigid.Pair (Rigid.Site n)}
  {w : GapVector → Rigid.Weights n} {a : GapVector → Rigid.Site n → ℝ}
  {X Y : GapVector → Rigid.Mat n}

theorem PairContinuous.edgeA (h : PairContinuous q x) (ha : ContinuousAt a x) :
    ContinuousAt (fun y => Edge.A (q y) (a y)) x := by
  apply matrix_at
  intro i j
  change ContinuousAt (fun y => if (q y).flip i = j then Edge.relative (q y) (a y) i else 0) x
  simp only [h.flip]
  split
  · exact h.relative ha i
  · exact continuousAt_const

theorem PairContinuous.edgeB (h : PairContinuous q x) (ha : ContinuousAt a x) :
    ContinuousAt (fun y => Edge.B (q y) (a y)) x := by
  apply matrix_at
  intro i j
  change ContinuousAt (fun y => if (q y).flip i = j then Edge.common (q y) (a y) i else 0) x
  simp only [h.flip]
  split
  · exact h.common ha i
  · exact continuousAt_const

theorem WeightContinuous.J (h : WeightContinuous w x) (hX : ContinuousAt X x) :
    ContinuousAt (fun y => Generator.J (w y) (X y)) x := by
  apply matrix_at
  intro i j
  change ContinuousAt (fun y => X y i j / ((w y).x i - (w y).x j)) x
  by_cases e : i = j
  · simp [e]; exact continuousAt_const
  exact (entry_at hX i j).div ((h.coord i).sub (h.coord j))
    (sub_ne_zero.mpr ((w x).x_injective.ne e))

theorem WeightContinuous.T (h : WeightContinuous w x) (hX : ContinuousAt X x) (i : Fin 4) :
    ContinuousAt (fun y => Generator.T (w y) i (X y)) x := by
  have hl := (leftInput n).continuous_of_finiteDimensional.continuousAt.comp hX
  have hr := (rightInput n).continuous_of_finiteDimensional.continuousAt.comp hX
  fin_cases i
  · exact (h.first.edgeA hl).add (h.first.edgeB hl)
  · exact h.first.edgeB hl
  · exact ((h.second.edgeA hr).add (h.second.edgeB hr)).add (h.J hX)
  · exact (h.second.edgeB hr).add (h.J hX)

theorem bracket_cont (ha : ContinuousAt X x) (hb : ContinuousAt Y x) :
    ContinuousAt (fun y => bracket (X y) (Y y)) x :=
  (ha.mul hb).sub (hb.mul ha)

theorem trace_cont (h : ContinuousAt X x) : ContinuousAt (fun y => (X y).trace) x :=
  (continuous_id.matrix_trace).continuousAt.comp h

theorem WeightContinuous.Z (h : WeightContinuous w x) (hY : ContinuousAt Y x) (i : Fin 4) :
    ContinuousAt (fun y => Rotation.Z (w y) (Generator.T (w y)) (Y y) i) x :=
  bracket_cont (h.T hY i) (h.symmetries i)

def paramsAt (w : GapVector → Rigid.Weights n) (y : GapVector) :=
  (w y).parameters (y 3) (y 4) (y 5) (y 6) (y 7)

variable {V : GapVector → Fin 4 → Rigid.Mat n}

theorem WeightContinuous.sumPair (h : WeightContinuous w x)
    (hV : ∀ i, ContinuousAt (fun y => V y i) x) :
    ContinuousAt (fun y => (paramsAt w y).sumPair (V y)) x :=
  ((h.weights 0).smul (hV 0)).add ((h.weights 1).smul (hV 1))

theorem WeightContinuous.diffPair (h : WeightContinuous w x)
    (hV : ∀ i, ContinuousAt (fun y => V y i) x) (i j : Fin 4) :
    ContinuousAt (fun y => (paramsAt w y).diffPair (V y) i j) x :=
  ((h.weights i).smul (hV i)).sub ((h.weights j).smul (hV j))

theorem WeightContinuous.eval (h : WeightContinuous w x) :
    ContinuousAt (fun y => (paramsAt w y).eval (realS (w y))) x := by
  have p := h.sumPair (V := fun y => realS (w y)) h.symmetries
  have d := h.diffPair (V := fun y => realS (w y)) h.symmetries
  have a := d 0 1
  have b := d 2 3
  have c (i : Fin 8) : ContinuousAt (fun y => y i) x := (continuous_apply i).continuousAt
  exact (((((c 3).smul (p.mul p)).add ((c 4).smul p)).add ((c 5).smul a)).add
    ((c 6).smul b)).add ((c 7).smul ((a.mul b).add (b.mul a)))

theorem WeightContinuous.derivative (h : WeightContinuous w x) (hY : ContinuousAt Y x) :
    ContinuousAt (fun y => (paramsAt w y).derivative
      (realS (w y)) (Rotation.Z (w y) (Generator.T (w y)) (Y y))) x := by
  have p := h.sumPair (V := fun y => realS (w y)) h.symmetries
  have d := h.diffPair (V := fun y => realS (w y)) h.symmetries
  have a := d 0 1
  have b := d 2 3
  let W := fun y => Rotation.Z (w y) (Generator.T (w y)) (Y y)
  have dp := h.sumPair (V := W) (h.Z hY)
  have dd := h.diffPair (V := W) (h.Z hY)
  have da := dd 0 1
  have db := dd 2 3
  have c (i : Fin 8) : ContinuousAt (fun y => y i) x := (continuous_apply i).continuousAt
  exact (((((c 3).smul ((dp.mul p).add (p.mul dp))).add ((c 4).smul dp)).add
    ((c 5).smul da)).add ((c 6).smul db)).add
    ((c 7).smul (((da.mul b).add (a.mul db)).add ((db.mul a).add (b.mul da))))

def formAt (w : GapVector → Rigid.Weights n) (y : GapVector) :=
  Rotation.B (w y) (Generator.T (w y)) (paramsAt w y)

theorem WeightContinuous.form (h : WeightContinuous w x) (hX : ContinuousAt X x)
    (hY : ContinuousAt Y x) :
    ContinuousAt (fun y => formAt w y (X y) (Y y)) x := by
  simp only [formAt,Rotation.B_apply,Rotation.raw,Rotation.rho]
  apply ContinuousAt.add
  · exact continuousAt_const.mul (trace_cont (hX.mul (h.derivative hY)))
  · rw [ContinuousAt]
    apply tendsto_finsetSum
    intro i _
    exact (h.weights i).mul
      (trace_cont ((h.T (bracket_cont h.eval hX) i).mul (h.Z hY i)))

end SynchronousBinary.Tsirelson.AppendixA
