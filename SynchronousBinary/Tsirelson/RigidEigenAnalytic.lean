import SynchronousBinary.Tsirelson.RigidBranch
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Analytic dependence of the actual case-I field, including both end rows. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix Filter Topology SynchronousBinary.Tsirelson.Word
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {x : GapVector} {q : GapVector → Rigid.Pair (Rigid.Site n)}
  {w : GapVector → Rigid.Weights n}

private theorem coordinate (i : Fin 8) : AnalyticAt ℝ (fun y : GapVector => y i) x :=
  (ContinuousLinearMap.proj i : GapVector →L[ℝ] ℝ).analyticAt _

structure WeightAnalytic (w : GapVector → Rigid.Weights n) (x : GapVector) : Prop where
  u : AnalyticAt ℝ (fun y => (w y).u) x
  v : AnalyticAt ℝ (fun y => (w y).v) x
  w₃ : AnalyticAt ℝ (fun y => (w y).w) x
  w₄ : AnalyticAt ℝ (fun y => (w y).z) x
  b : AnalyticAt ℝ (fun y => (w y).b) x

structure PairAnalytic (q : GapVector → Rigid.Pair (Rigid.Site n)) (x : GapVector) : Prop where
  u : AnalyticAt ℝ (fun y => (q y).u) x
  v : AnalyticAt ℝ (fun y => (q y).v) x
  d : ∀ i, AnalyticAt ℝ (fun y => (q y).x i) x
  endpt : ∀ y, (q y).endpt = (q x).endpt
  flip : ∀ y, (q y).flip = (q x).flip

theorem weight_analytic (h : ∀ᶠ y in 𝓝 x, Matches (w y) (pad8 y)) : WeightAnalytic w x := by
  have hb : AnalyticAt ℝ (fun y => Rigid.slope n (weightsOf y)) x :=
    by
      simp only [Rigid.slope,weightsOf,Function.comp_apply]
      exact (((analyticAt_const.add (coordinate _)).add (coordinate _)).sub
        (coordinate _)).div analyticAt_const (Rigid.size_pos n).ne'
  exact ⟨analyticAt_const.congr (h.mono fun _ hy => hy.u.symm),
    (coordinate 0).congr (h.mono fun _ hy => hy.v.symm),
    (coordinate 1).congr (h.mono fun _ hy => hy.w.symm),
    (coordinate 2).congr (h.mono fun _ hy => hy.z.symm),
    hb.congr (h.mono fun _ hy => (Rigid.Matches_b hy).symm)⟩

theorem WeightAnalytic.coord (h : WeightAnalytic w x) (i : Rigid.Site n) :
    AnalyticAt ℝ (fun y => (w y).x i) x := by
  simp only [Rigid.Weights.x,Rigid.coord]
  split
  · exact (h.u.add h.v).sub (analyticAt_const.mul h.b)
  · exact (analyticAt_const.mul h.b).sub (h.u.add h.v)

theorem WeightAnalytic.first (h : WeightAnalytic w x) :
    PairAnalytic (fun y => (w y).first) x :=
  ⟨h.u,h.v,h.coord,fun _ => rfl,fun _ => rfl⟩

theorem WeightAnalytic.second (h : WeightAnalytic w x) :
    PairAnalytic (fun y => (w y).second) x :=
  ⟨h.w₃,h.w₄,fun i => h.b.sub (h.coord i),fun _ => rfl,fun _ => rfl⟩

theorem PairAnalytic.diag (h : PairAnalytic q x) (i : Rigid.Site n) :
    AnalyticAt ℝ (fun y => (q y).f i) x := by
  simp only [Rigid.Pair.f,h.endpt]
  by_cases he : i = (q x).endpt
  · simp only [if_pos he]; exact analyticAt_const
  simp only [if_neg he]
  exact ((((h.d i).pow 2).add (h.u.pow 2)).sub (h.v.pow 2)).div
    ((analyticAt_const.mul h.u).mul (h.d i)) (mul_ne_zero
      (mul_ne_zero (by norm_num) (q x).hu.ne') ((q x).interior_ne_zero he))

theorem PairAnalytic.amp (h : PairAnalytic q x) (i : Rigid.Site n) :
    AnalyticAt ℝ (fun y => (q y).g i) x := by
  by_cases hi : i = (q x).endpt
  · have hz (y) : (q y).g i = 0 := by rw [hi,← h.endpt y]; exact (q y).g_endpt
    simp only [hz]
    exact analyticAt_const
  let f := fun y => 1 - (q y).f i ^ 2
  have hf : AnalyticAt ℝ f x := analyticAt_const.sub ((h.diag i).pow 2)
  have hp : 0 < f x := (q x).interior_sq hi
  have ha : AnalyticAt ℝ (fun t => Real.exp (Real.log (f t) * (1/2))) x :=
    (((analyticAt_log hp).comp hf).mul (analyticAt_const (v := (1 / 2 : ℝ)))).rexp'
  apply ha.congr
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hp)] with t ht
  change _ = Real.sqrt (f t)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]


theorem PairAnalytic.D (h : PairAnalytic q x) (i j : Rigid.Site n) :
    AnalyticAt ℝ (fun y => (q y).D i j) x := by
  simp only [Rigid.Pair.D,Matrix.diagonal_apply]
  split
  · exact h.d i
  · exact analyticAt_const

theorem PairAnalytic.diff (h : PairAnalytic q x) (i j : Rigid.Site n) :
    AnalyticAt ℝ (fun y => difference (q y) i j) x := by
  simp only [difference_alt,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  apply AnalyticAt.sub _ (h.D i j)
  apply AnalyticAt.mul (analyticAt_const.mul h.u)
  simp only [Rigid.Pair.S_apply,h.flip]
  apply AnalyticAt.add
  · split
    · exact h.diag i
    · exact analyticAt_const
  · split
    · exact h.amp i
    · exact analyticAt_const

private theorem matrix_mul_at {U V : GapVector → Rigid.Mat n}
    (hU : ∀ i j, AnalyticAt ℝ (fun y => U y i j) x)
    (hV : ∀ i j, AnalyticAt ℝ (fun y => V y i j) x)
    (i j : Rigid.Site n) :
    AnalyticAt ℝ (fun y => (U y * V y) i j) x := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hU i k).mul (hV k j)

theorem WeightAnalytic.field (h : WeightAnalytic w x) (i j : Rigid.Site n) :
    AnalyticAt ℝ (fun y => physicalK (w y) (pad8 y) i j) x := by
  simp only [physicalK,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,pow_two]
  apply AnalyticAt.add
  · apply AnalyticAt.add
    · apply AnalyticAt.add
      · exact ((coordinate 3).mul (matrix_mul_at h.first.D h.first.D i j)).add
          ((coordinate 4).mul (h.first.D i j))
      · exact (coordinate 5).mul (h.first.diff i j)
    · exact (coordinate 6).mul (h.second.diff i j)
  · exact (coordinate 7).mul ((matrix_mul_at h.first.diff h.second.diff i j).add
      (matrix_mul_at h.second.diff h.first.diff i j))

end SynchronousBinary.Tsirelson.AppendixA
