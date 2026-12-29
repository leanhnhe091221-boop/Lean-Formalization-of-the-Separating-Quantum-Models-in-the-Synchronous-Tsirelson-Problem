import SynchronousBinary.Tsirelson.ResponseLift
import SynchronousBinary.Tsirelson.ResponseLiftDef

/-! The cancellation in (12.7), over an arbitrary auxiliary tracial
algebra. The same constant works for both directions of comparison. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.Response.Phys
open scoped Matrix.Norms.Frobenius ComplexOrder
open Lift (Mat tensor center moment)
variable {d : ℕ} {A : Type*}

def amp [Ring A] [Algebra ℝ A] (W : Fin d → V d) (B : Fin d → A) : Mat A d :=
  ∑ i, tensor (W i).val (B i)

variable (H : V d →L[ℝ] V d) (g : Fin d → V d)

def riesz (i : Fin d) := Ring.inverse H (g i)

theorem riesz_apply (hH : IsUnit H) (i : Fin d) : H (riesz H g i) = g i := by
  change (H * Ring.inverse H) (g i) = g i
  rw [Ring.mul_inverse_cancel _ hH]
  rfl

theorem response_row_zero (hg : ∑ i, g i = 0) (i : Fin d) :
    ∑ j, response H g i j = 0 := by
  unfold response
  rw [← map_sum,← map_sum,hg,map_zero,map_zero]

theorem response_col_zero (hg : ∑ i, g i = 0) (j : Fin d) :
    ∑ i, response H g i j = 0 := by
  let X := Ring.inverse H (g j)
  have he : (dual d (∑ i, g i)) X = ∑ i, response H g i j := by
    rw [map_sum,_root_.sum_apply]
    rfl
  rw [← he,hg,map_zero]
  rfl

lemma amp_traceless [Ring A] [Algebra ℝ A] (B : Fin d → A) : (amp g B).trace = 0 := by
  simp [amp,Matrix.trace_sum,Lift.tensor_trace,traceless]

lemma amp_self [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A] {B : Fin d → A}
    (hb : ∀ i, IsSelfAdjoint (B i)) : IsSelfAdjoint (amp g B) := by
  unfold IsSelfAdjoint amp
  simp only [star_sum,Lift.tensor_star,symm,fun i => (hb i).star_eq]

section Trace
variable [CStarAlgebra A] [PartialOrder A] (θ : A →ₚ[ℂ] ℂ)

theorem amp_pair (B : Fin d → A) (Y : Mat A d) :
    Lift.trace θ (amp g B * Y) = Lift.pair θ B (fun i => Lift.read (g i).val Y) :=
  Lift.trace_tensor_sum θ (fun i => (g i).val) B Y

theorem riesz_quad (B : Fin d → A) :
    Lift.trace θ (amp g B * amp (riesz H g) B) = quad (response H g) (moment θ B) := by
  unfold amp
  rw [Lift.trace_two_sums]
  simp only [quad,response,dual_apply,riesz]

theorem riesz_center (hg : ∑ i, g i = 0) (hθ : θ 1 = 1) (Q : Fin d → A) :
    Lift.trace θ (amp g (center Q) * amp (riesz H g) (center Q)) =
      quad (response H g) (moment θ Q) := by
  rw [riesz_quad]
  exact Lift.center_quad θ hθ Q _ (response_row_zero H g hg) (response_col_zero H g hg)

/-- The lower bound (12.7). The mixed term involving Y cancels without
any assumption on the operator norm of Y. -/
theorem lower (hg : ∑ i, g i = 0) (hθ : θ 1 = 1) (Q : Fin d → A)
    (Y : Mat A d) (l : Fin d → ℝ) (smooth cusp c e f : ℝ)
    (hs : Lift.trace θ (amp g (center Q) * Y) -
      Lift.trace θ (amp g (center Q) * amp (riesz H g) (center Q)) / 2 ≤ smooth + e)
    (hw : -Lift.trace θ (amp g (center Q) * Y) + lin l (moment θ Q) + c ≤ cusp + f) :
    lin l (moment θ Q) - quad (response H g) (moment θ Q) / 2 + c ≤
      smooth + cusp + e + f := by
  rw [← riesz_center H g θ hg hθ]
  linarith only [hs,hw]

/-- The converse comparison at the tracial trial velocity. -/
theorem upper (hg : ∑ i, g i = 0) (hθ : θ 1 = 1) (Q : Fin d → A)
    (l : Fin d → ℝ) (smooth cusp c e f : ℝ)
    (hs : smooth ≤ Lift.trace θ (amp g (center Q) * amp (riesz H g) (center Q)) / 2 + e)
    (hw : cusp ≤ -Lift.trace θ (amp g (center Q) * amp (riesz H g) (center Q)) +
      lin l (moment θ Q) + c + f) :
    smooth + cusp ≤ lin l (moment θ Q) - quad (response H g) (moment θ Q) / 2 + c + e + f := by
  rw [← riesz_center H g θ hg hθ]
  linarith only [hs,hw]

end Trace
end SynchronousBinary.Tsirelson.Response.Phys
