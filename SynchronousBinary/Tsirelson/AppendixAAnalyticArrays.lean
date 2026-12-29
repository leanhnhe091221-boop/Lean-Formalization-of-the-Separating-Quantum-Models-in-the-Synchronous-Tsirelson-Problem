import SynchronousBinary.Tsirelson.AppendixAWeights
import SynchronousBinary.Tsirelson.RigidEigenAnalytic

/-! The physical coefficients of (9.6) are real analytic in any
analytic choice of eigenvectors. The fixed endpoint branches vanish
identically and all divisions on the remaining edges are regular. -/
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

theorem matrix_analytic
    (h : ∀ i j, AnalyticAt ℝ (fun y => X y i j) x) : AnalyticAt ℝ X x := by
  let L : (Rigid.Site n → Rigid.Site n → ℝ) ≃ₗ[ℝ] Rigid.Mat n := Matrix.ofLinearEquiv ℝ
  have H : AnalyticAt ℝ (fun y i j => X y i j) x :=
    AnalyticAt.pi (f := fun i y j => X y i j) (fun i =>
      AnalyticAt.pi (f := fun j y => X y i j) (h i))
  exact (L.toLinearMap.toContinuousLinearMap.analyticAt _).comp H

theorem entry_analytic (h : AnalyticAt ℝ X x) (i j : Rigid.Site n) :
    AnalyticAt ℝ (fun y => X y i j) x :=
  ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.analyticAt _).comp h

theorem PairAnalytic.S (h : PairAnalytic q x) :
    AnalyticAt ℝ (fun y => (q y).S) x := by
  apply matrix_analytic
  intro i j
  simp only [Rigid.Pair.S_apply,h.flip]
  apply AnalyticAt.fun_add
  · split
    · exact h.diag i
    · exact analyticAt_const
  · split
    · exact h.amp i
    · exact analyticAt_const

theorem PairAnalytic.T (h : PairAnalytic q x) :
    AnalyticAt ℝ (fun y => (q y).T) x := by
  have hd : AnalyticAt ℝ (fun y => (q y).D) x := matrix_analytic h.D
  exact (h.v.inv (q x).hv.ne').smul (hd.sub (h.u.smul h.S))

theorem WeightAnalytic.symmetries (h : WeightAnalytic w x) (j : Fin 4) :
    AnalyticAt ℝ (fun y => realS (w y) j) x := by
  fin_cases j
  · exact h.first.S
  · exact h.first.T
  · exact h.second.S
  · exact h.second.T

theorem WeightAnalytic.weights (h : WeightAnalytic w x) (j : Fin 4) :
    AnalyticAt ℝ (fun y => realW (w y) j) x := by
  fin_cases j
  · exact h.u
  · exact h.v
  · exact h.w₃
  · exact h.w₄

theorem PairAnalytic.relative (h : PairAnalytic q x) (ha : AnalyticAt ℝ a x)
    (i : Rigid.Site n) : AnalyticAt ℝ (fun y => Edge.relative (q y) (a y) i) x := by
  by_cases he : i = (q x).endpt
  · have hz (y) : (q y).g i = 0 := by rw [he,← h.endpt y]; exact (q y).g_endpt
    simp only [Edge.relative,hz,mul_zero,div_zero]
    exact analyticAt_const
  have hd : AnalyticAt ℝ (fun y => 2 * (q y).u * (q y).g i) x :=
    (analyticAt_const.mul h.u).mul (h.amp i)
  exact (((ContinuousLinearMap.proj i : (Rigid.Site n → ℝ) →L[ℝ] ℝ).analyticAt _).comp ha).div hd
    (mul_ne_zero (mul_ne_zero (by norm_num) (q x).hu.ne') ((q x).g_pos he).ne')

theorem PairAnalytic.common (h : PairAnalytic q x) (ha : AnalyticAt ℝ a x)
    (i : Rigid.Site n) : AnalyticAt ℝ (fun y => Edge.common (q y) (a y) i) x := by
  by_cases he : i = (q x).endpt
  · have hz (y) : (q y).g i = 0 := by rw [he,← h.endpt y]; exact (q y).g_endpt
    simp only [Edge.common,Edge.relative,hz,mul_zero,div_zero,zero_mul,neg_zero,zero_div]
    exact analyticAt_const
  exact ((h.u.mul (h.relative ha i)).mul (h.diag i)).neg.div (h.d i)
    ((q x).interior_ne_zero he)

theorem PairAnalytic.edgeA (h : PairAnalytic q x) (ha : AnalyticAt ℝ a x) :
    AnalyticAt ℝ (fun y => Edge.A (q y) (a y)) x := by
  apply matrix_analytic
  intro i j
  change AnalyticAt ℝ (fun y => if (q y).flip i = j then Edge.relative (q y) (a y) i else 0) x
  simp only [h.flip]
  split
  · exact h.relative ha i
  · exact analyticAt_const

theorem PairAnalytic.edgeB (h : PairAnalytic q x) (ha : AnalyticAt ℝ a x) :
    AnalyticAt ℝ (fun y => Edge.B (q y) (a y)) x := by
  apply matrix_analytic
  intro i j
  change AnalyticAt ℝ (fun y => if (q y).flip i = j then Edge.common (q y) (a y) i else 0) x
  simp only [h.flip]
  split
  · exact h.common ha i
  · exact analyticAt_const

theorem WeightAnalytic.J (h : WeightAnalytic w x) (hX : AnalyticAt ℝ X x) :
    AnalyticAt ℝ (fun y => Generator.J (w y) (X y)) x := by
  apply matrix_analytic
  intro i j
  change AnalyticAt ℝ (fun y => X y i j / ((w y).x i - (w y).x j)) x
  by_cases e : i = j
  · simp [e]; exact analyticAt_const
  exact (entry_analytic hX i j).div ((h.coord i).sub (h.coord j))
    (sub_ne_zero.mpr ((w x).x_injective.ne e))

theorem WeightAnalytic.T (h : WeightAnalytic w x) (hX : AnalyticAt ℝ X x) (i : Fin 4) :
    AnalyticAt ℝ (fun y => Generator.T (w y) i (X y)) x := by
  have hl := ((leftInput n).toContinuousLinearMap.analyticAt _).comp hX
  have hr := ((rightInput n).toContinuousLinearMap.analyticAt _).comp hX
  fin_cases i
  · exact (h.first.edgeA hl).add (h.first.edgeB hl)
  · exact h.first.edgeB hl
  · exact ((h.second.edgeA hr).add (h.second.edgeB hr)).add (h.J hX)
  · exact (h.second.edgeB hr).add (h.J hX)

theorem bracket_analytic (ha : AnalyticAt ℝ X x) (hb : AnalyticAt ℝ Y x) :
    AnalyticAt ℝ (fun y => bracket (X y) (Y y)) x :=
  (ha.mul hb).sub (hb.mul ha)

theorem trace_analytic (h : AnalyticAt ℝ X x) : AnalyticAt ℝ (fun y => (X y).trace) x :=
  ((traceLinearMap (Rigid.Site n) ℝ ℝ).toContinuousLinearMap.analyticAt _).comp h

theorem WeightAnalytic.Z (h : WeightAnalytic w x) (hY : AnalyticAt ℝ Y x) (i : Fin 4) :
    AnalyticAt ℝ (fun y => Rotation.Z (w y) (Generator.T (w y)) (Y y) i) x :=
  bracket_analytic (h.T hY i) (h.symmetries i)

variable {V : GapVector → Fin 4 → Rigid.Mat n}

theorem WeightAnalytic.sumPair (h : WeightAnalytic w x)
    (hV : ∀ i, AnalyticAt ℝ (fun y => V y i) x) :
    AnalyticAt ℝ (fun y => (paramsAt w y).sumPair (V y)) x :=
  ((h.weights 0).smul (hV 0)).add ((h.weights 1).smul (hV 1))

theorem WeightAnalytic.diffPair (h : WeightAnalytic w x)
    (hV : ∀ i, AnalyticAt ℝ (fun y => V y i) x) (i j : Fin 4) :
    AnalyticAt ℝ (fun y => (paramsAt w y).diffPair (V y) i j) x :=
  ((h.weights i).smul (hV i)).sub ((h.weights j).smul (hV j))

theorem WeightAnalytic.eval (h : WeightAnalytic w x) :
    AnalyticAt ℝ (fun y => (paramsAt w y).eval (realS (w y))) x := by
  have p := h.sumPair (V := fun y => realS (w y)) h.symmetries
  have d := h.diffPair (V := fun y => realS (w y)) h.symmetries
  have a := d 0 1
  have b := d 2 3
  have c (i : Fin 8) : AnalyticAt ℝ (fun y => y i) x := (ContinuousLinearMap.proj i : GapVector →L[ℝ] ℝ).analyticAt _
  exact (((((c 3).smul (p.mul p)).add ((c 4).smul p)).add ((c 5).smul a)).add
    ((c 6).smul b)).add ((c 7).smul ((a.mul b).add (b.mul a)))

theorem WeightAnalytic.derivative (h : WeightAnalytic w x) (hY : AnalyticAt ℝ Y x) :
    AnalyticAt ℝ (fun y => (paramsAt w y).derivative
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
  have c (i : Fin 8) : AnalyticAt ℝ (fun y => y i) x := (ContinuousLinearMap.proj i : GapVector →L[ℝ] ℝ).analyticAt _
  exact (((((c 3).smul ((dp.mul p).add (p.mul dp))).add ((c 4).smul dp)).add
    ((c 5).smul da)).add ((c 6).smul db)).add
    ((c 7).smul (((da.mul b).add (a.mul db)).add ((db.mul a).add (b.mul da))))

theorem WeightAnalytic.form (h : WeightAnalytic w x) (hX : AnalyticAt ℝ X x)
    (hY : AnalyticAt ℝ Y x) :
    AnalyticAt ℝ (fun y => formAt w y (X y) (Y y)) x := by
  simp only [formAt,Rotation.B_apply,Rotation.raw,Rotation.rho]
  apply AnalyticAt.fun_add
  · exact analyticAt_const.mul (trace_analytic (hX.mul (h.derivative hY)))
  · apply Finset.analyticAt_fun_sum
    intro i _
    exact (h.weights i).mul
      (trace_analytic ((h.T (bracket_analytic h.eval hX) i).mul (h.Z hY i)))

variable {U : GapVector → Rigid.Mat n}

theorem rot_analytic (hU : AnalyticAt ℝ U x) (a b : Rigid.Site n) :
    AnalyticAt ℝ (fun y => Rotation.rot (U y) a b) x := by
  apply matrix_analytic
  intro i j
  simp only [Rotation.rot_apply]
  exact (entry_analytic hU i a).mul (entry_analytic hU j b)

theorem arrays_analytic (f : Option (Fin 8) → Rigid.Site n)
    (h : ∀ᶠ y in 𝓝 x, Matches (w y) (pad8 y)) (hU : AnalyticAt ℝ U x) :
    AnalyticAt ℝ (arrayM w U f) x ∧ AnalyticAt ℝ (arrayR w U f) x := by
  have hw := weight_analytic h
  have B (a b c d) := hw.form (rot_analytic hU a b) (rot_analytic hU c d)
  have H (a b) : AnalyticAt ℝ (fun y => Rotation.H (formAt w y) (U y) a b) x :=
    ((B a a b b).add (B b b a a)).div_const (c := 2)
  have N (a b) : AnalyticAt ℝ (fun y => Rotation.N (formAt w y) (U y) a b) x :=
    ((B a b b a).add (B b a a b)).div_const (c := 2)
  constructor
  · refine AnalyticAt.pi (f := fun i y => arrayM w U f y i) (fun i =>
      AnalyticAt.pi (f := fun j y => arrayM w U f y i j) (fun j => ?_))
    simp only [arrayM,Rotation.M]
    apply AnalyticAt.fun_sub
    · exact (((H _ _).sub (H _ _)).sub (H _ _)).add (H _ _)
    · split
      · exact analyticAt_const.mul (N _ _)
      · exact analyticAt_const
  · refine AnalyticAt.pi (f := fun i y => arrayR w U f y i) (fun i =>
      AnalyticAt.pi (f := fun j y => arrayR w U f y i j) (fun j => ?_))
    simp only [arrayR,Rotation.R]
    split
    · exact analyticAt_const
    · exact ((N _ _).sub (N _ _)).sub (N _ _)

end SynchronousBinary.Tsirelson.AppendixA
