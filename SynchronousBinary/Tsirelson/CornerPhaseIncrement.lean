import SynchronousBinary.Tsirelson.CornerPhaseBridge
import SynchronousBinary.Tsirelson.ContrastRotation
import SynchronousBinary.Tsirelson.ResponseLiftTracialWave
import SynchronousBinary.Tsirelson.ResponseLiftBound
import SynchronousBinary.Tsirelson.EmbeddingPhysicalTrace
import SynchronousBinary.Tsirelson.GlobalCriticalBranch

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
variable {d : ℕ} {A B : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {z κ β U μ δ L ξ C η b : ℝ} {s l : Fin d → ℝ}

structure CornerParameters (z κ β U μ δ : ℝ) (s l : Fin d → ℝ) (L ξ : ℝ) : Prop where
  hz : z = κ*U+1/2
  hu : 2 ≤ U
  hm : μ ∈ Set.Icc (0:ℝ) 1
  hb : β ∈ Set.Ioc (0:ℝ) (1/32)
  hk : 0 < κ
  hk' : κ ≤ 1
  hd : δ ∈ Set.Ioc (0:ℝ) 1
  hd' : δ ≤ κ^2
  hi : Function.Injective s
  hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 4
  hL : 0 ≤ L
  hg : ∀ i j, i ≠ j → |(s i - s j)⁻¹| ≤ L
  hp : ∀ i, ∃ n : ℤ, |invCurve U μ β (s i) / δ - n - κ / rad μ β (s i) * (-l) i| ≤ κ*ξ

def combinedError (l : Fin d → ℝ) (C L κ δ ξ η : ℝ) : ℝ :=
  (d:ℝ)*κ + ((d:ℝ)+2+4*(d:ℝ)^2)*η + totalError (-l) L (4*(C+1)) κ δ ξ

theorem combinedError_tendsto {ι : Type*} {F : Filter ι} (l : Fin d → ℝ) (C L η : ℝ)
    {κ δ ξ : ι → ℝ} (hk : Tendsto κ F (𝓝 0)) (hd : Tendsto δ F (𝓝 0))
    (he : Tendsto ξ F (𝓝 0)) :
    Tendsto (fun i => combinedError l C L (κ i) (δ i) (ξ i) η) F
      (𝓝 (((d:ℝ)+2+4*(d:ℝ)^2)*η)) := by
  unfold combinedError
  simpa only [mul_zero,zero_add,add_zero] using
    (((hk.const_mul (d:ℝ)).add_const (((d:ℝ)+2+4*(d:ℝ)^2)*η)).add
      (totalError_tendsto (-l) L (4*(C+1)) hk hd he))

def Radii (C η b : ℝ) : Prop :=
    ∀ {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Nontrivial B]
      (τ : B →ₚ[ℂ] ℂ), τ 1 = 1 → (∀ x y, τ (x*y) = τ (y*x)) →
    ∀ {D : GlobalCritical.Data} {R W : Fin 4 → B} {t γ : ℝ},
    0 < t → t < b → γ < b → D.Control R γ → TangentBound R W C →
    (∃ Z : Fin 4 → B, Projections Z ∧
      (∀ i, two τ (Z i-R i-t • W i) ≤ η*t) ∧
      (D.energy τ Z - D.energy τ R)/t^2 ≤ D.bilin τ R W W / 2 + η) ∧
    ((∀ Z, Projections Z → D.energy τ R ≤ D.energy τ Z) →
      ∀ P, Projections P → (∀ i, two τ (P i-R i) ≤ C*t) →
        D.bilin τ R W (t⁻¹ • (P-R)) - D.bilin τ R W W / 2 ≤
          (D.energy τ P - D.energy τ R)/t^2 + η)

theorem radii (C : ℝ) (hC : 1 ≤ C) (hη : 0 < η) : ∃ b : ℝ, 0 < b ∧ Radii C η b :=
  smooth_comparison C η hC hη

def score (τ : B →ₚ[ℂ] ℂ) (q : Objective) (P : Fin 4 → B) :=
  thresholdScore τ q.C q.b q.a q.y P

def velocity (R P : Fin 4 → B) (t : ℝ) := t⁻¹ • (P-R)

theorem scaled_two (τ : B →ₚ[ℂ] ℂ) (x : B) {t : ℝ} (ht : 0 < t) :
    two τ (t • x) = t * two τ x := by
  unfold two
  rw [←Complex.coe_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]

theorem velocity_le (τ : B →ₚ[ℂ] ℂ) {R P : Fin 4 → B} {t : ℝ} (ht : 0 < t)
    (h : ∀ i, two τ (P i-R i) ≤ C*t) (i : Fin 4) :
    two τ (velocity R P t i) ≤ C := by
  change two τ (t⁻¹ • (P i-R i)) ≤ C
  rw [scaled_two τ _ (inv_pos.mpr ht),inv_mul_le_iff₀ ht,mul_comm]
  exact h i

omit [PartialOrder B] [StarOrderedRing B] in
theorem velocity_identity {R P : Fin 4 → B} {t : ℝ} (ht : 0 < t) :
    (∑ i, R i) + t • (∑ i, velocity R P t i) = ∑ i, P i := by
  simp only [velocity,Pi.smul_apply,Pi.sub_apply,Finset.smul_sum,smul_inv_smul₀ ht.ne',
    Finset.sum_sub_distrib,add_sub_cancel]

omit [PartialOrder B] [StarOrderedRing B] in
theorem velocity_sa {R P : Fin 4 → B} (hr : Projections R) (hp : Projections P) (t : ℝ) :
    IsSelfAdjoint (∑ i, velocity R P t i) := by
  simp only [velocity,Pi.smul_apply,Pi.sub_apply,←Finset.smul_sum,Finset.sum_sub_distrib]
  exact (IsSelfAdjoint.all _).smul ((GlobalCritical.Data.sum_sa hp).sub
    (GlobalCritical.Data.sum_sa hr))

namespace CornerParameters

variable (h : CornerParameters z κ β U μ δ s l L ξ)
include h

theorem error_le : 2 * (κ*β*δ^3/6) ≤ κ * (κ*δ)^2 := by
  have he := h.hd.1
  have hk := h.hk
  calc
    _ = κ * δ^2 * (β/3 * δ) := by ring
    _ ≤ κ * δ^2 * κ^2 := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left he.le (by linarith [h.hb.2] : β/3 ≤ 1)).trans h.hd') (by positivity)
    _ = _ := by ring

theorem cost_increment (τ : B →ₚ[ℂ] ℂ) (cyc : ∀ x y, τ (x*y) = τ (y*x)) (hτ : τ 1 = 1)
    (α : ℝ) (r : Fin 4 → ℝ) (ε : ℝ) {R P : Fin 4 → B}
    (hr : Projections R) (hp : Projections P) :
    let D := curvedData z α r ε κ β U μ δ
    let q := curvedObjective α r ε κ β U μ δ h.hk h.hd.1
    let f := clippedWave U μ β κ δ
    |(d:ℝ)*(score τ q P - score τ q R)/(κ*δ)^2 -
      ((d:ℝ)*((D.energy τ P - D.energy τ R)/(κ*δ)^2) +
        (d:ℝ)*(τ (cfc f (∑ i, P i)) - τ (cfc f (∑ i, R i))).re/(κ*δ)^2)| ≤ d*κ := by
  intro D q f
  have hc (S) (hs : Projections S) :
      |score τ q S - (D.energy τ S + (τ (cfc f (∑ i, S i))).re +
        curvedConstant z κ β U μ δ)| ≤ κ*β*δ^3/6 :=
    curved_bridge τ cyc hτ α r ε h.hz h.hu h.hm h.hb h.hk h.hd S hs
  have ha := (abs_sub _ _).trans ((add_le_add (hc P hp) (hc R hr)).trans
    (by rw [←two_mul];exact h.error_le : _ ≤ κ * (κ*δ)^2))
  rw [Complex.sub_re]
  have ht := mul_pos h.hk h.hd.1
  apply le_trans (le_of_eq _) ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg d)) (sq_nonneg (κ*δ))).trans_eq _)
  · rw [←Nat.abs_cast (R:=ℝ) d,←abs_mul,←abs_of_pos (by positivity : 0 < (κ*δ)^2),←abs_div]
    apply congrArg abs
    simp only [Nat.abs_cast,abs_of_pos (by positivity : 0 < (κ*δ)^2)]
    ring
  · rw [←mul_assoc,mul_div_cancel_right₀ _ (by positivity)]

theorem wave_increment (θ : A →ₚ[ℂ] ℂ) (τ : B →ₚ[ℂ] ℂ) (p : B ≃⋆ₐ[ℂ] Mat A d)
    (hdec : ∀ x, (d:ℝ) * (τ x).re = ∑ i, (θ (p x i i)).re)
    (hθ : θ 1 = 1) (cyc : ∀ x y, τ (x*y) = τ (y*x)) (hτ : τ 1 = 1)
    (hd : 0 < d) {R P : Fin 4 → B} (hr : Projections R) (hp : Projections P)
    (he : p (∑ i, R i) = Matrix.diagonal (fun i => s i • (1:A)))
    (hv : ∀ i, two τ (P i-R i) ≤ (C+1)*(κ*δ)) :
    let f := clippedWave U μ β κ δ
    let X := ∑ i, velocity R P (κ*δ) i
    |(d:ℝ) * (τ (cfc f (∑ i, P i)) - τ (cfc f (∑ i, R i))).re / (κ*δ)^2 +
      ∑ j, ((θ (cfc (fun x : ℝ => |x|) (p X j j + (-l) j • (1 : A)))).re - |(-l) j|)/2| ≤
      totalError (-l) L (4*(C+1)) κ δ ξ := by
  have ht := mul_pos h.hk h.hd.1
  have heq := velocity_identity (R:=R) (P:=P) ht
  have hl : 0 ≤ ∑ i, P i := Finset.sum_nonneg fun i _ => (hp i).nonneg
  have hu : (∑ i, P i) ≤ (4:ℝ) • (1:B) := by
    simpa [←Algebra.algebraMap_eq_smul_one, map_ofNat] using (Finset.sum_le_sum (s := Finset.univ) fun i _ => (hp i).le_one)
  have hb := Blocks.tracial_corner θ τ p hdec hθ cyc hτ hd s (-l) h.hi h.hs h.hL h.hg
    h.hm h.hb h.hk h.hd h.hp _ _ he (velocity_sa hr hp _) (sum_two_le τ (velocity_le τ ht hv))
    (heq.symm ▸ hl) (heq.symm ▸ hu)
  dsimp only at hb
  rw [heq] at hb
  exact hb

end CornerParameters
end SynchronousBinary.Tsirelson.Response.Lift
