import SynchronousBinary.Tsirelson.ThresholdCenter
import SynchronousBinary.Tsirelson.ThresholdBridge
import SynchronousBinary.Tsirelson.RigidCenterRotation
import SynchronousBinary.Tsirelson.AppendixAAnalyticArrays
/-! Persistence of the strict coefficient signs across the equal-weight point. -/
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

lemma center_M_continuous (hv : AnalyticAt ℝ V center)
    (f : Option (Fin 8) → Site n) (i : Fin 8) :
    ContinuousAt (fun y => arrayM (extended n) V f y i i) center := by
  have hw := extended_analytic n
  have B (a b c d) := hw.form (rot_analytic hv a b) (rot_analytic hv c d)
  have H (a b) :
      AnalyticAt ℝ (fun y => Rotation.H (formAt (extended n) y) (V y) a b) center :=
    ((B a a b b).add (B b b a a)).div_const (c := 2)
  have N (a b) :
      AnalyticAt ℝ (fun y => Rotation.N (formAt (extended n) y) (V y) a b) center :=
    ((B a b b a).add (B b a a b)).div_const (c := 2)
  apply AnalyticAt.continuousAt (𝕜 := ℝ)
  simp only [arrayM,Rotation.M, if_true]
  exact ((((H _ _).sub (H _ _)).sub (H _ _)).add (H _ _)).sub
    (analyticAt_const.mul (N _ _))

lemma center_signs (hj : Legal (Threshold.Physical.dim n) j)
    (hr : AnalyticAt ℝ r center) (he : r center = diagRoots (extended n center))
    (hv : AnalyticAt ℝ V center) (h₀ : V center = 1) :
    ∀ᶠ y in 𝓝 center, signedGaps (limitingCoefficients (selected r (labels hj) y)
      (arrayM (extended n) V (labels hj) y)) := by
  let q := extended n center
  have ha : q.a ≤ 3 := (extended_near n).self_of_nhds.small.le
  have hm (i) : arrayM (extended n) V (labels hj) center i i = diagonalM q j i := by
    rw [arrayM,h₀]
    exact Rotation.M_base (Generator.rules q) hj i
  have hz : selected r (labels hj) center = diagonalZ q j := by
    funext i
    simp only [selected,he,diagRoots,labels,q,Weights.x_zero]
    rfl

  have ht := (selected_analytic (f := labels hj) hr).continuousAt.tendsto
  rw [hz] at ht
  have hd (i) : Tendsto (fun y => arrayM (extended n) V (labels hj) y i i /
      selected r (labels hj) y i) (𝓝 center) (𝓝 (diagonalM q j i / diagonalZ q j i)) := by
    rw [←hm i]
    exact (center_M_continuous hv (labels hj) i).tendsto.div
      (tendsto_pi_nhds.mp ht i) (diagonalZ_pos ha hj i).ne'
  apply (Rigid.diagonal_signed ha hj).eventually
  exact fun i => (hd i).add (hd 7)

lemma center_least (he : r center = diagRoots (extended n center)) :
    StrictLeast (r center) 0 := by
  rw [he]
  intro i hi
  let q := extended n center
  have ha : q.a ≤ 3 := (extended_near n).self_of_nhds.small.le
  change diagRoots q 0 < diagRoots q i
  apply sub_pos.mp
  simpa only [diagRoots,Word.diagonalGap,←q.x_site,q.x_zero] using q.diag_pos ha i hi

end Physical
end SynchronousBinary.Tsirelson.Threshold
