import SynchronousBinary.Tsirelson.WordGenerator
import SynchronousBinary.Tsirelson.RigidBranch

/-! Continuity of the section generators in (9.8). On unmatched
endpoints the generator row is zero for all parameters. The remaining
denominators are nonzero by the defining strict inequalities. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix Filter Topology Physical
open SynchronousBinary.Tsirelson.Word
open SynchronousBinary.Tsirelson.Word.Generator
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {x : GapVector} {q : GapVector → Rigid.Pair (Rigid.Site n)}
  {w : GapVector → Rigid.Weights n}

structure WeightContinuous (w : GapVector → Rigid.Weights n) (x : GapVector) : Prop where
  u : ContinuousAt (fun y => (w y).u) x
  v : ContinuousAt (fun y => (w y).v) x
  w₃ : ContinuousAt (fun y => (w y).w) x
  w₄ : ContinuousAt (fun y => (w y).z) x
  b : ContinuousAt (fun y => (w y).b) x

structure PairContinuous (q : GapVector → Rigid.Pair (Rigid.Site n)) (x : GapVector) : Prop where
  u : ContinuousAt (fun y => (q y).u) x
  v : ContinuousAt (fun y => (q y).v) x
  d : ∀ i, ContinuousAt (fun y => (q y).x i) x
  endpt : ∀ y, (q y).endpt = (q x).endpt
  flip : ∀ y, (q y).flip = (q x).flip

theorem weight_continuous (h : ∀ᶠ y in 𝓝 x, Matches (w y) (pad8 y)) : WeightContinuous w x := by
  have hb : ContinuousAt (fun y => Rigid.slope n (weightsOf y)) x :=
    (Rigid.slope_continuous n).continuousAt.comp
      (continuous_pi fun i => continuous_apply (weightIndex i)).continuousAt
  exact ⟨continuousAt_const.congr (h.mono fun _ hy => hy.u.symm),
    (continuous_apply (0 : Fin 8)).continuousAt.congr (h.mono fun _ hy => hy.v.symm),
    (continuous_apply (1 : Fin 8)).continuousAt.congr (h.mono fun _ hy => hy.w.symm),
    (continuous_apply (2 : Fin 8)).continuousAt.congr (h.mono fun _ hy => hy.z.symm),
    hb.congr (h.mono fun _ hy => (Rigid.Matches_b hy).symm)⟩

theorem WeightContinuous.coord (h : WeightContinuous w x) (i : Rigid.Site n) :
    ContinuousAt (fun y => (w y).x i) x := by
  simp only [Rigid.Weights.x,Rigid.coord]
  split
  · exact (h.u.add h.v).sub (continuousAt_const.mul h.b)
  · exact (continuousAt_const.mul h.b).sub (h.u.add h.v)

theorem WeightContinuous.first (h : WeightContinuous w x) :
    PairContinuous (fun y => (w y).first) x :=
  ⟨h.u,h.v,h.coord,fun _ => rfl,fun _ => rfl⟩

theorem WeightContinuous.second (h : WeightContinuous w x) :
    PairContinuous (fun y => (w y).second) x :=
  ⟨h.w₃,h.w₄,fun i => h.b.sub (h.coord i),fun _ => rfl,fun _ => rfl⟩

theorem matrix_at {X : GapVector → Rigid.Mat n}
    (h : ∀ i j, ContinuousAt (fun y => X y i j) x) : ContinuousAt X x :=
  continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => h i j

theorem entry_at {X : GapVector → Rigid.Mat n} (h : ContinuousAt X x) (i j : Rigid.Site n) :
    ContinuousAt (fun y => X y i j) x :=
  (continuous_apply_apply i j).continuousAt.comp h

theorem PairContinuous.diag (h : PairContinuous q x) (i : Rigid.Site n) :
    ContinuousAt (fun y => (q y).f i) x := by
  simp only [Rigid.Pair.f,h.endpt]
  by_cases he : i = (q x).endpt
  · simp only [if_pos he]; exact continuousAt_const
  simp only [if_neg he]
  exact ((((h.d i).pow 2).add (h.u.pow 2)).sub (h.v.pow 2)).div
    ((continuousAt_const.mul h.u).mul (h.d i)) (mul_ne_zero
      (mul_ne_zero (by norm_num) (q x).hu.ne') ((q x).interior_ne_zero he))

theorem PairContinuous.amp (h : PairContinuous q x) (i : Rigid.Site n) :
    ContinuousAt (fun y => (q y).g i) x :=
  (continuousAt_const.sub ((h.diag i).pow 2)).sqrt

theorem PairContinuous.S (h : PairContinuous q x) :
    ContinuousAt (fun y => (q y).S) x := by
  apply matrix_at
  intro i j
  simp only [Rigid.Pair.S_apply,h.flip]
  apply ContinuousAt.add
  · split
    · exact h.diag i
    · exact continuousAt_const
  · split
    · exact h.amp i
    · exact continuousAt_const

theorem PairContinuous.T (h : PairContinuous q x) :
    ContinuousAt (fun y => (q y).T) x := by
  have hd : ContinuousAt (fun y => (q y).D) x := by
    apply matrix_at
    intro i j
    simp only [Rigid.Pair.D,Matrix.diagonal_apply]
    split
    · exact h.d i
    · exact continuousAt_const
  exact (h.v.inv₀ (q x).hv.ne').smul (hd.sub (h.u.smul h.S))

theorem WeightContinuous.symmetries (h : WeightContinuous w x) (j : Fin 4) :
    ContinuousAt (fun y => realS (w y) j) x := by
  fin_cases j
  · exact h.first.S
  · exact h.first.T
  · exact h.second.S
  · exact h.second.T

theorem WeightContinuous.weights (h : WeightContinuous w x) (j : Fin 4) :
    ContinuousAt (fun y => realW (w y) j) x := by
  fin_cases j
  · exact h.u
  · exact h.v
  · exact h.w₃
  · exact h.w₄

variable {a : GapVector → Rigid.Site n → ℝ}

theorem PairContinuous.relative (h : PairContinuous q x) (ha : ContinuousAt a x)
    (i : Rigid.Site n) : ContinuousAt (fun y => Edge.relative (q y) (a y) i) x := by
  by_cases he : i = (q x).endpt
  · have hz (y) : (q y).g i = 0 := by rw [he,← h.endpt y]; exact (q y).g_endpt
    simp only [Edge.relative,hz,mul_zero,div_zero]
    exact continuousAt_const
  exact (continuousAt_pi.mp ha i).div ((continuousAt_const.mul h.u).mul (h.amp i))
    (mul_ne_zero (mul_ne_zero (by norm_num) (q x).hu.ne') ((q x).g_pos he).ne')

theorem PairContinuous.common (h : PairContinuous q x) (ha : ContinuousAt a x)
    (i : Rigid.Site n) : ContinuousAt (fun y => Edge.common (q y) (a y) i) x := by
  by_cases he : i = (q x).endpt
  · have hz (y) : (q y).g i = 0 := by rw [he,← h.endpt y]; exact (q y).g_endpt
    simp only [Edge.common,Edge.relative,hz,mul_zero,div_zero,zero_mul,neg_zero,zero_div]
    exact continuousAt_const
  exact ((h.u.mul (h.relative ha i)).mul (h.diag i)).neg.div (h.d i)
    ((q x).interior_ne_zero he)

end SynchronousBinary.Tsirelson.AppendixA
