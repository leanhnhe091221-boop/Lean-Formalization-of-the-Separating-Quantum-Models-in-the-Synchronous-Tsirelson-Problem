import SynchronousBinary.Tsirelson.CornerPhaseIncrement
import SynchronousBinary.Tsirelson.CornerPhaseTrial

/-! §12.3. Normalized increments at a moving anchor and the common
parameters used for trial and competitor estimates. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Lift
open MatrixAnalysis Rigid Rigid.LinearRepair Blocks Threshold Filter Topology
open GlobalCritical TracialUltrapower
open Phys (V response amp riesz bilinearLift)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Matrix.Norms.Frobenius CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
variable {d k : ℕ} {A B : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {z κ β U μ δ L ξ C η b err : ℝ} {s l : Fin d → ℝ}

private theorem pair_velocity_le (θ : A →ₚ[ℂ] ℂ) (τ : B →ₚ[ℂ] ℂ)
    (p : B ≃⋆ₐ[ℂ] Mat A d) (hdec : ∀ x, (d:ℝ) * (τ x).re = ∑ i, (θ (p x i i)).re)
    (hθ : θ 1 = 1) (cyθ : ∀ x y, θ (x*y) = θ (y*x))
    (hd : 0 < d) (Q : Fin d → A) (hq : ∀ i, IsStarProjection (Q i))
    {W Y : Fin 4 → B} (he : ∀ i, two τ (Y i-W i) ≤ η) :
    pair θ (center Q) (fun i => p (∑ j, W j) i i) ≤
      pair θ (center Q) (fun i => p (∑ j, Y j) i i) + 4*(d:ℝ)^2*η := by
  have ht := sum_two_le τ (U := fun i => Y i-W i) he
  rw [Finset.sum_sub_distrib,two_symm] at ht
  let X := (∑ j, W j) - ∑ j, Y j
  have hdb : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h (i : Fin d) :
      (θ (center Q i * p (∑ j, W j) i i)).re - (θ (center Q i * p (∑ j, Y j) i i)).re ≤
        (d:ℝ) * (4*η) := by
    rw [←Complex.sub_re,←map_sub,←mul_sub,←Matrix.sub_apply,←map_sub]
    apply (Complex.re_le_norm _).trans
    apply (Response.trace_pair_bound θ cyθ _ _).trans
    have hq' : ‖θ.toPreGNS (center Q i)‖ ≤ 1 :=
      (traceTwoNorm_le θ hθ _).trans ((Phys.norm_center Q hq i).trans (by norm_num))
    apply (mul_le_of_le_one_left (norm_nonneg _) hq').trans
    have hdiag : ‖θ.toPreGNS (p X i i)‖ ≤ (d:ℝ)*‖τ.toPreGNS X‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow]
      exact (diag_bound θ τ p hdec X i).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
    exact hdiag.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  rw [←sub_le_iff_le_add',pair,pair,←Finset.sum_sub_distrib]
  exact (Finset.sum_le_sum (fun i _ => h i)).trans_eq (by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring)

private theorem velocity_trial (τ : B →ₚ[ℂ] ℂ) (hτ : τ 1 = 1)
    {R P W : Fin 4 → B} {t : ℝ} (ht : 0 < t) (he : η ≤ 1)
    (hw : TangentBound R W C) (hp : ∀ i, two τ (P i-R i-t • W i) ≤ η*t) :
    (∀ i, two τ (velocity R P t i-W i) ≤ η) ∧
      (∀ i, two τ (P i-R i) ≤ (C+1)*t) := by
  have h (i) : two τ (velocity R P t i-W i) ≤ η := by
    apply le_of_mul_le_mul_left _ ht
    rw [← scaled_two τ _ ht,smul_sub,velocity,Pi.smul_apply,Pi.sub_apply,
      smul_inv_smul₀ ht.ne',mul_comm]
    exact hp i
  refine ⟨h,fun i => ?_⟩
  have ht' := (traceTwoNorm_le τ hτ (W i)).trans (hw.norm i)
  have hi := two_add τ (velocity R P t i-W i) (W i)
  rw [sub_add_cancel] at hi
  have hu : two τ (velocity R P t i) ≤ C+1 := hi.trans
    ((add_le_add ((h i).trans he) ht').trans_eq (by ring))
  have hv := mul_le_mul_of_nonneg_left hu ht.le
  rwa [←scaled_two τ _ ht,velocity,Pi.smul_apply,Pi.sub_apply,smul_inv_smul₀ ht.ne',
    mul_comm] at hv

namespace CornerParameters

variable (h : CornerParameters z κ β U μ δ s l L ξ)
include h

theorem upper [Nontrivial B] (α : ℝ) (r : Fin 4 → ℝ) (ε : ℝ)
    (hη : η ∈ Set.Ioc (0:ℝ) 1) (hb : Radii C η b) (ht : κ*δ < b) (hg : 2*|κ| < b)
    (herr : combinedError l C L κ δ ξ η ≤ err) (hd : 0 < d)
    (θ : A →ₚ[ℂ] ℂ) (τ : B →ₚ[ℂ] ℂ) (p : B ≃⋆ₐ[ℂ] Mat A d)
    (hdec : ∀ x, (d:ℝ) * (τ x).re = ∑ i, (θ (p x i i)).re)
    (hθ : θ 1 = 1) (cyθ : ∀ x y, θ (x*y) = θ (y*x))
    (cyc : ∀ x y, τ (x*y) = τ (y*x)) (hτ : τ 1 = 1)
    (H : V d →L[ℝ] V d) (g : Fin d → V d) (Q : Fin d → A)
    (hq : ∀ i, IsStarProjection (Q i)) (R : Fin 4 → B)
    (hD : (curvedData z α r ε κ β U μ δ).Control R (2*|κ|))
    (he : p (∑ i, R i) = Matrix.diagonal (fun i => s i • (1:A)))
    (hw : TrialEstimate θ τ p H g Q (curvedData z α r ε κ β U μ δ) R C (κ*δ) η) :
    let q := curvedObjective α r ε κ β U μ δ h.hk h.hd.1
    ∃ P : Fin 4 → B, Projections P ∧ UpperEstimate H g θ Q l
      ((d:ℝ) * (score τ q P - score τ q R) / (κ*δ)^2) err := by
  intro q
  obtain ⟨W,hW,hbil,hr,_⟩ := hw
  have ht' := mul_pos h.hk h.hd.1
  obtain ⟨P,hP,hv,hs⟩ := (hb τ hτ cyc ht' ht hg hD hW).1
  obtain ⟨hY,hV⟩ := velocity_trial τ hτ ht' hη.2 hW hv
  let X := ∑ i, velocity R P (κ*δ) i
  have hx := velocity_sa hD.proj hP (κ*δ)
  have hp := pair_velocity_le θ τ p hdec hθ cyθ hd Q hq hY
  have hc := h.cost_increment τ cyc hτ α r ε hD.proj hP
  have hw := h.wave_increment θ τ p hdec hθ cyc hτ hd hD.proj hP he hV
  dsimp only at hc hw
  have ha (i : Fin d) : CFC.abs (p X i i + (-l) i • (1:A)) =
      cfc (fun x : ℝ => |x|) (p X i i + (-l) i • (1:A)) := by
    have hsa : IsSelfAdjoint (p X i i + (-l) i • (1:A)) :=
      (diag_sa p hx i).add ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one A))
    simpa only [Real.norm_eq_abs] using CFC.abs_eq_cfc_norm _ hsa
  let D := curvedData z α r ε κ β U μ δ
  let f := clippedWave U μ β κ δ
  refine ⟨P,hP,upper_from_corner H g l θ cyθ Q hq (fun i => p X i i)
    (diag_sa p hx) (d*((D.energy τ P - D.energy τ R)/(κ*δ)^2))
    (d*(τ (cfc f (∑ i, P i)) - τ (cfc f (∑ i, R i))).re/(κ*δ)^2)
    _ (((d:ℝ)+1)*η) (totalError (-l) L (4*(C+1)) κ δ ξ) (4*(d:ℝ)^2*η) err ?_ ?_ ?_ ?_⟩
  · simp only [ha]
    exact hw
  · rw [hr]
    exact hp
  · unfold D
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg d),hbil,hη.1]
  · unfold combinedError at herr
    unfold q D f
    linarith only [(abs_le.mp hc).2,herr,hη.1]

theorem lower [Nontrivial B] [NeZero k] (α : ℝ) (r : Fin 4 → ℝ) (ε : ℝ)
    (hη : η ∈ Set.Ioc (0:ℝ) 1) (hb : Radii C η b) (ht : κ*δ < b) (hg : 2*|κ| < b)
    (herr : combinedError l C L κ δ ξ η ≤ err) (hd : 0 < d)
    (τ : B →ₚ[ℂ] ℂ) (p : B ≃⋆ₐ[ℂ] Mat (CMatrix k) d)
    (hdec : ∀ x, (d:ℝ) * (τ x).re = ∑ i, (matrixTrace k (p x i i)).re)
    (cyc : ∀ x y, τ (x*y) = τ (y*x)) (hτ : τ 1 = 1)
    (H : V d →L[ℝ] V d) (g : Fin d → V d) (R : Fin 4 → B)
    (hD : (curvedData z α r ε κ β U μ δ).Control R (2*|κ|))
    (he : p (∑ i, R i) = Matrix.diagonal (fun i => s i • (1:CMatrix k)))
    (hw : ∀ Q : Fin d → CMatrix k, (∀ i, IsStarProjection (Q i)) →
      TrialEstimate (matrixTrace k) τ p H g Q (curvedData z α r ε κ β U μ δ) R C (κ*δ) η)
    (hmin : ∀ Z, Projections Z → (curvedData z α r ε κ β U μ δ).energy τ R ≤
      (curvedData z α r ε κ β U μ δ).energy τ Z)
    (P : Fin 4 → B) (hp : Projections P) (hv : ∀ i, two τ (P i-R i) ≤ C*(κ*δ)) :
    let q := curvedObjective α r ε κ β U μ δ h.hk h.hd.1
    ∃ Q : Fin d → CMatrix k, (∀ i, IsStarProjection (Q i)) ∧
      LowerEstimate H g (matrixTrace k) Q l
        ((d:ℝ) * (score τ q P - score τ q R) / (κ*δ)^2) err := by
  intro q
  have ht' := mul_pos h.hk h.hd.1
  have hv' (i) : two τ (P i-R i) ≤ (C+1)*(κ*δ) :=
    (hv i).trans (mul_le_mul_of_nonneg_right (by linarith) ht'.le)
  let X := ∑ i, velocity R P (κ*δ) i
  have hx := velocity_sa hD.proj hp (κ*δ)
  have hwave := h.wave_increment (matrixTrace k) τ p hdec
    (by rw [matrixTrace_eq,normalizedTrace_one]) cyc hτ hd hD.proj hp he hv'
  have hc := h.cost_increment τ cyc hτ α r ε hD.proj hp
  dsimp only at hc hwave
  simp only [matrixTrace_eq] at hwave
  obtain ⟨Q,hQ,hce⟩ := Lift.matrix_corner (fun i => p X i i) (diag_sa p hx) (-l)
  obtain ⟨W,hW,hbil,_,hmix⟩ := hw Q hQ
  have hs := (hb τ hτ cyc ht' ht hg hD hW).2 hmin P hp hv
  have hmix' := hmix P hp hv
  let Y := amp (riesz H g) (center Q)
  refine ⟨Q,hQ,0,-bilinearLift H (matrixTrace k) Y Y / 2,bias (matrixTrace k) (-l) (center Q),
    0,0,?_,?_,?_⟩
  · simp [bilinearLift,trace,Y,neg_div]
  · simp [read,pair]
  · unfold X velocity at hce
    simp only [Pi.smul_apply,Pi.sub_apply] at hce
    simp only [velocity,Pi.smul_apply,Pi.sub_apply] at hwave
    unfold q Y
    unfold combinedError at herr
    have h0 : 0 ≤ (d:ℝ)^2*η := mul_nonneg (sq_nonneg _) hη.1.le
    linarith only [hce,(abs_le.mp hwave).1,(abs_le.mp hc).1,herr,hbil,hmix',h0,
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg d),hη.1]

end CornerParameters
end SynchronousBinary.Tsirelson.Response.Lift
