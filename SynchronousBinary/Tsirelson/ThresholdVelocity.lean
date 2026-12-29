import SynchronousBinary.Tsirelson.ThresholdDirections
import SynchronousBinary.Tsirelson.ThresholdRescale
import SynchronousBinary.Tsirelson.RigidEigenBranch
/-! The physical line through the diagonal field. -/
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

def run (p : Weights n) (u v z t : ℝ) : GapVector :=
  ![p.v,p.w,p.z,1,-100,t*u,t*v,t*z]

@[simp] lemma run_zero (p : Weights n) (u v z : ℝ) :
    run p u v z 0 = diagPoint p := by
  simp only [run,diagPoint,zero_mul]

lemma run_diff (p : Weights n) (u v z : ℝ) :
    DifferentiableAt ℝ (run p u v z) 0 := by
  rw [differentiableAt_pi]
  intro i
  fin_cases i <;> simp [run]

lemma run_form (hp : GoodWeights p) (u v z t : ℝ) :
    formAt (physicalWeights n) (run p u v z t) = form p u v z t := by
  rw [formAt,paramsAt,run,physicalWeights_line hp]
  rfl

lemma diag_array (hp : GoodWeights p) (hj : Legal (Threshold.Physical.dim n) j)
    (hv : V (diagPoint p) = 1) (i : Fin 8) :
    arrayM (physicalWeights n) V (labels hj) (diagPoint p) i i = diagonalM p j i := by
  rw [arrayM,formAt,paramsAt,hv,physicalWeights_diag hp]
  exact Rotation.M_base (Generator.rules p) hj i

theorem directions_of_near (hp : GoodWeights p) (hj : Legal (Threshold.Physical.dim n) j)
    (hv : V (diagPoint p) = 1)
    (hb : ∀ᶠ y in 𝓝 (diagPoint p), FrameAt r V y)
    (h : ∀ᶠ y in 𝓝 (diagPoint p), GoodFive (arrayR (physicalWeights n) V (labels hj) y)) :
    DirectionsFive p.a p.b p.h p.g j := by
  apply directions_of_rotations hp hj
  intro u v z
  have hd := run_diff p u v z
  have ht := hd.continuousAt.tendsto
  rw [run_zero] at ht
  refine ⟨V ∘ run p u v z, ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply,run_zero,hv]
  · exact (ht.eventually hb).mono fun _ hy => hy.orth
  · have hv' : DifferentiableAt ℝ V (run p u v z 0) := by
      rw [run_zero]
      exact hb.self_of_nhds.analytic.differentiableAt
    obtain ⟨D,hD⟩ := hv'.comp 0 hd
    obtain ⟨he⟩ := hD
    exact ⟨D, ⟨he⟩⟩
  · apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [ht.eventually h] with t hh
    have eq : arrayR (physicalWeights n) V (labels hj) (run p u v z t) =
        fun i k => Rotation.R (form p u v z t) (V (run p u v z t)) 0
          (position hj i) (position hj k) := by
      funext i k
      rw [arrayR,run_form hp]
      rfl
    rw [eq] at hh
    exact hh

end Physical
end SynchronousBinary.Tsirelson.Threshold
