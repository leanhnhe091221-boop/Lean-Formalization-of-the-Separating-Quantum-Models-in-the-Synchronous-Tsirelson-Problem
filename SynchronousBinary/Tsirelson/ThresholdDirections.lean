import SynchronousBinary.Tsirelson.WordEndpoint
import SynchronousBinary.Tsirelson.WordGeneratorRules
import SynchronousBinary.Tsirelson.WordBasis
import SynchronousBinary.Tsirelson.ThresholdFiveFlow
/-! Differentiating the polarized response in the actual eigenbasis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
namespace SynchronousBinary.Tsirelson.Threshold
open Filter _root_.SynchronousBinary.Tsirelson.Word
open scoped Topology
namespace Physical

open Matrix Rigid Word.Rotation
open scoped Matrix.Norms.Frobenius
variable {n : ℕ} {j : Fin 8 → ℕ} {w : Weights n}

/-- Physical pairing along the three field directions in (9.12). -/
def form (w : Weights n) (u v z t : ℝ) : RealPair n :=
  B w (Generator.T w) (w.parameters 1 (-100) (t*u) (t*v) (t*z))

lemma form_zero (u v z : ℝ) :
    form w u v z 0 = B w (Generator.T w) (base w) := by
  rw [form,B_perturb,zero_smul,add_zero]

lemma entry_deriv (hw : GoodWeights w) (u v z : ℝ)
    {V : ℝ → Rigid.Mat n} (hv : V 0 = 1)
    (ho : ∀ᶠ t in 𝓝 (0:ℝ), (V t)ᵀ * V t = 1) (hd : DifferentiableAt ℝ V 0)
    (hj : Legal (dim n) j) {i k : Fin 8} (hik : i ≠ k) :
    HasDerivAt (fun t => form w u v z t
      (rot (V t) (position hj i) (position hj k)) (rot (V t) (position hj k) (position hj i)))
      (variation w.b w.h w.g u v z (first w.a w.b j) (second w.a w.b j) i k) 0 := by
  have he : position hj i ≠ position hj k :=
    fun h => hik (hj.distinct (congrArg Fin.val h))
  have hr := Generator.rules w
  simp only [form,B_perturb]
  have h := rotation_affine_local (B w (Generator.T w) (base w)) (B w (Generator.T w) (perturb w u v z))
    V (position hj i) (position hj k) (unit_left hr he) (unit_right hr he.symm) hv ho hd
  rw [B_apply, formula_9_12 hr hw.admissible w.hb.ne' _ _ _ he] at h
  exact h

theorem N_deriv (hw : GoodWeights w) (u v z : ℝ)
    {V : ℝ → Rigid.Mat n} (hv : V 0 = 1)
    (ho : ∀ᶠ t in 𝓝 (0:ℝ), (V t)ᵀ * V t = 1) (hd : DifferentiableAt ℝ V 0)
    (hj : Legal (dim n) j) {i k : Fin 8} (hik : i ≠ k) :
    HasDerivAt (fun t => N (form w u v z t) (V t) (position hj i) (position hj k))
      (variation w.b w.h w.g u v z (first w.a w.b j) (second w.a w.b j) i k) 0 := by
  let D := variation w.b w.h w.g u v z (first w.a w.b j) (second w.a w.b j)
  have he : (D i k + D k i)/2 = D i k := by
    unfold D variation
    ring
  have h := ((entry_deriv hw u v z hv ho hd hj hik).add
    (entry_deriv hw u v z hv ho hd hj hik.symm)).div_const 2
  rw [he] at h
  exact h

/-- Only the off-diagonal coefficients survive the two eliminations.
The row and column from the ground state can be removed at each positive t. -/
theorem directions_of_rotations (hw : GoodWeights w) (hj : Legal (dim n) j)
    (h : ∀ u v z : ℝ, ∃ V : ℝ → Rigid.Mat n, V 0 = 1 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), (V t)ᵀ * V t = 1) ∧ DifferentiableAt ℝ V 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), GoodFive (fun i k =>
        R (form w u v z t) (V t) 0 (position hj i) (position hj k))) :
    DirectionsFive w.a w.b w.h w.g j := by
  intro u v z
  obtain ⟨V,hv,ho,hd,ht⟩ := h u v z
  refine ⟨fun t i k => N (form w u v z t) (V t) (position hj i) (position hj k),
    fun i => w.x (position hj i), fun k => w.x (position hj k)-100, 0, 0, ?_, ?_, ?_⟩
  · intro i k hik
    have he : position hj i ≠ position hj k :=
      fun e => hik (hj.distinct (congrArg Fin.val e))
    dsimp only
    rw [hv,form_zero,N_base (Generator.rules w) he]
    ring
  · intro i k hik
    simp only [Pi.zero_apply,add_zero]
    exact N_deriv hw u v z hv ho hd hj hik
  · filter_upwards [ht] with t hh
    exact hh.gauge (fun i => -N (form w u v z t) (V t) (position hj i) 0)
      (fun k => -N (form w u v z t) (V t) 0 (position hj k)) fun i k hik => by
        have he : position hj i ≠ position hj k :=
          fun e => hik (hj.distinct (congrArg Fin.val e))
        rw [R,if_neg he]
        ring

end Physical
end SynchronousBinary.Tsirelson.Threshold
