import SynchronousBinary.Tsirelson.AppendixAWeights
import SynchronousBinary.Tsirelson.RigidEigenAnalytic
/-! The removable singularity at the equal-weight reference point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
namespace SynchronousBinary.Tsirelson.Threshold
open Filter _root_.SynchronousBinary.Tsirelson.Word
open scoped Topology
namespace Physical

open AppendixA Matrix Rigid
open scoped Matrix.Norms.L2Operator Classical
variable {n : ℕ} {x : GapVector} {j : Fin 8 → ℕ} {p : Weights n}
  {r : GapVector → Site n → ℝ} {V : GapVector → Rigid.Mat n}

/-- The singleton has zero diagonal sum at equal weights, but the corresponding
symmetries extend across that hyperplane by the fixed endpoint formulas. -/
structure WeakMatch (q : Weights n) (x : GapVector) : Prop where
  first : q.u = 1
  second : q.v = x 0
  third : q.w = x 1
  fourth : q.z = x 2
  slope : q.b = Rigid.slope n (weightsOf x)
  sign : q.sign = -1

lemma weak_near (n : ℕ) :
    ∀ᶠ x in 𝓝 center, ∃ q : Weights n, WeakMatch q x := by
  have ht : Tendsto weightsOf (𝓝 center) (𝓝 1) := by
    rw [← center_weights]
    exact (continuous_pi fun i => continuous_apply (weightIndex i)).continuousAt
  have hp : ∀ᶠ t : Rigid.Params in 𝓝 1, ∀ i, 0 < t i :=
    eventually_all.mpr fun i =>
      continuousAt_const.eventually_lt (continuous_apply i).continuousAt (by simp)
  have hb : ∀ᶠ t : Rigid.Params in 𝓝 1, 0 < Rigid.slope n t := by
    apply continuousAt_const.eventually_lt (slope_continuous n).continuousAt
    rw [slope_one]
    exact div_pos (by norm_num) (size_pos n)

  filter_upwards [ht.eventually hp,ht.eventually hb,ht.eventually (nearby_interior n)]
    with x hx hb' hi
  let t := weightsOf x
  have he : size n * Rigid.slope n t = 1+t 0+t 1+(-1)*t 2 := by
    rw [Rigid.slope,mul_div_cancel₀ _ (size_pos n).ne']
    ring
  exact ⟨⟨1,t 0,t 1,t 2,Rigid.slope n t,-1,by norm_num,hx 0,hx 1,hx 2,
    hb',by norm_num,he,hi⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

def extended (n : ℕ) (x : GapVector) : Weights n :=
  if h : ∃ q : Weights n, WeakMatch q x then h.choose else caseII n

lemma extended_near (n : ℕ) : ∀ᶠ y in 𝓝 center, WeakMatch (extended n y) y := by
  filter_upwards [weak_near n] with y hy
  rw [extended,dif_pos hy]
  exact hy.choose_spec

lemma WeakMatch.canonical (h : WeakMatch p x) (ha : AdmissibleAt n x) :
    physicalWeights n x = p := by
  have hd : p.w ≠ p.z := by
    rw [h.third,h.fourth]
    have hw := ha.match_weights
    exact fun he => hw.different (hw.w.trans (he.trans hw.z.symm))
  apply Matches.physicalWeights_eq
  exact ⟨h.first,h.second,h.third,h.fourth,h.sign,hd,rfl,rfl⟩

lemma WeakMatch.small (h : WeakMatch p center) : p.a < 3 := by
  rw [Weights.a,h.first,h.second]
  change (1:ℝ)+1 < 3
  norm_num

lemma extended_analytic (n : ℕ) : WeightAnalytic (extended n) center := by
  have coordinate (i : Fin 8) : AnalyticAt ℝ (fun y : GapVector => y i) center :=
    (ContinuousLinearMap.proj i : GapVector →L[ℝ] ℝ).analyticAt _
  have hb : AnalyticAt ℝ (fun y => Rigid.slope n (weightsOf y)) center := by
    simp only [Rigid.slope,weightsOf,Function.comp_apply]
    exact (((analyticAt_const.add (coordinate _)).add (coordinate _)).sub
      (coordinate _)).div analyticAt_const (size_pos n).ne'
  have h := extended_near n
  exact ⟨analyticAt_const.congr (h.mono fun _ hy => hy.first.symm),
    (coordinate 0).congr (h.mono fun _ hy => hy.second.symm),
    (coordinate 1).congr (h.mono fun _ hy => hy.third.symm),
    (coordinate 2).congr (h.mono fun _ hy => hy.fourth.symm),
    hb.congr (h.mono fun _ hy => hy.slope.symm)⟩

end Physical
end SynchronousBinary.Tsirelson.Threshold
