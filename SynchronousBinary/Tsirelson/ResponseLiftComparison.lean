import SynchronousBinary.Tsirelson.ResponseLiftHessian
import SynchronousBinary.Tsirelson.EmbeddingComparison

/-! The final comparison in the proof of Theorem 12.1. The two estimates
use the actual physical Hessian, an auxiliary algebra and the same anchor.
Changing the baseline absorbs the common constant from centering. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Response
open MatrixAnalysis Rigid.LinearRepair
open Phys (V response amp riesz bilinearLift)
open Lift (center pair bias offset moment)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Matrix.Norms.Frobenius CStarAlgebra

variable {d : ℕ} {A : Type*} [CStarAlgebra A] [PartialOrder A]
  (H : V d →L[ℝ] V d) (g : Fin d → V d) (θ : A →ₚ[ℂ] ℂ)
  (Q : Fin d → A) (l : Fin d → ℝ)

namespace Lift

/-- The smooth estimate (12.6) and the one-sided corner estimate (12.5).
The split into two terms can include an independent approximation error. -/
def LowerEstimate (cost err : ℝ) : Prop :=
  ∃ (Y : Mat A d) (s w e f : ℝ),
    bilinearLift H θ (amp (riesz H g) (center Q)) Y -
      bilinearLift H θ (amp (riesz H g) (center Q)) (amp (riesz H g) (center Q)) / 2 ≤ s + e ∧
    -pair θ (center Q) (fun i => read (g i).val Y) + bias θ (-l) (center Q) ≤ w + f ∧
    s + w + e + f ≤ cost + err

/-- Trial-side smooth and corner estimates along the Riesz velocity. -/
def UpperEstimate (cost err : ℝ) : Prop :=
  ∃ (s w e f : ℝ),
    s ≤ bilinearLift H θ (amp (riesz H g) (center Q)) (amp (riesz H g) (center Q)) / 2 + e ∧
    w ≤ -pair θ (center Q) (fun i => read (g i).val (amp (riesz H g) (center Q))) +
      bias θ (-l) (center Q) + f ∧
    cost + e + f ≤ s + w + err

variable {H g θ Q l} {cost err : ℝ}

theorem LowerEstimate.bound (h : LowerEstimate H g θ Q l cost err)
    (hH : IsUnit H) (hg : ∑ i, g i = 0) (hθ : θ 1 = 1)
    (hq : ∀ i, IsStarProjection (Q i)) :
    lin l (moment θ Q) - quad (response H g) (moment θ Q) / 2 + offset (-l) ≤ cost + err := by
  obtain ⟨Y,s,w,e,f,hs,hw,hc⟩ := h
  simp only [bilinearLift,Phys.ampOp_riesz H hH] at hs
  rw [← Phys.amp_pair,center_bias θ hθ Q hq,neg_neg,← add_assoc] at hw
  exact (Phys.lower H g θ hg hθ Q Y l s w _ e f hs hw).trans hc

theorem UpperEstimate.bound (h : UpperEstimate H g θ Q l cost err)
    (hH : IsUnit H) (hg : ∑ i, g i = 0) (hθ : θ 1 = 1)
    (hq : ∀ i, IsStarProjection (Q i)) :
    cost ≤ lin l (moment θ Q) - quad (response H g) (moment θ Q) / 2 + offset (-l) + err := by
  obtain ⟨s,w,e,f,hs,hw,hc⟩ := h
  simp only [bilinearLift,Phys.ampOp_riesz H hH] at hs
  rw [← Phys.amp_pair,center_bias θ hθ Q hq,neg_neg,← add_assoc] at hw
  have hu := Phys.upper H g θ hg hθ Q l s w _ e f hs hw
  linarith only [hu,hc]

lemma matrix_moment {k : ℕ} (P : Fin d → CMatrix k) :
    moment (matrixTrace k) P = matrixMoments P := by
  funext i j
  rw [moment,matrixTrace_eq,normalizedTrace,Complex.div_natCast_re]
  rfl

lemma offset_baseline (hd : 0 < d) {t : ℝ} (ht : 0 < t) (x b c : ℝ) :
    (d:ℝ) * (x - (b + t^2*c/d)) / t^2 = d * (x-b) / t^2 - c := by
  have h : (d:ℝ) ≠ 0 := by positivity
  field_simp
  ring

end Lift

/-- From the uncentered increment estimates to one finite comparison in
(12.2), including the anchor choice for every admissible matrix size. -/
def Comparison.ofLift (hd : 0 < d) (hH : IsUnit H) (hg : ∑ i, g i = 0)
    (hθ : θ 1 = 1) (hq : ∀ i, IsStarProjection (Q i))
    (obj : Objective) (z : Band.System) (ht : obj.Compared z)
    (R : Fin 4 → CMatrix d) (hr : ∀ i, IsStarProjection (R i))
    (anchor t window err : ℝ) (hp : 0 < t) (hw : 0 < window)
    (trial : Lift.UpperEstimate H g θ Q l (d * (obj.value z - anchor) / t^2) err)
    (matrix : ∀ k : ℕ, 0 < k → ∀ P : Fin 4 → CMatrix (d*k), (∀ i, IsStarProjection (P i)) →
      obj.finite P ≤ obj.finite R + window →
      ∃ Q' : Fin d → CMatrix k, (∀ i, IsStarProjection (Q' i)) ∧
        Lift.LowerEstimate H g (matrixTrace k) Q' l (d * (obj.finite P - anchor) / t^2) err) :
    Comparison l (response H g) (moment θ Q) err where
  q := obj
  z := z
  transfer := ht
  R := R
  projections := hr
  baseline := anchor + t^2 * offset (-l) / d
  t := t
  pos := hp
  window := window
  width := hw
  trial := by
    rw [Lift.offset_baseline hd hp]
    linarith only [trial.bound hH hg hθ hq]
  lower k hk P hP hn := by
    obtain ⟨Q',hQ',h⟩ := matrix k hk P hP hn
    refine ⟨Q',hQ',?_⟩
    have ht' : matrixTrace k 1 = 1 := by
      rw [matrixTrace_eq,normalizedTrace,Matrix.trace_one,Fintype.card_fin,div_self (by positivity)]
    rw [Lift.offset_baseline hd hp,← Lift.matrix_moment]
    linarith only [h.bound hH hg ht' hQ']

end SynchronousBinary.Tsirelson.Response
