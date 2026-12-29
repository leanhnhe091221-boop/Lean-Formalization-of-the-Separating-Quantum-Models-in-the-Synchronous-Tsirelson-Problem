import SynchronousBinary.Tsirelson.ResponseLiftEnergy
import SynchronousBinary.Tsirelson.CornerPhaseTrial
import SynchronousBinary.Tsirelson.ResponseTrialChange

/-! A uniform physical certificate for the trial in (12.6) and (12.7). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Response.Lift
open GlobalCritical Rigid Rigid.LinearRepair
open Phys (V amp riesz response bilinearLift)
open scoped ComplexOrder Matrix.Norms.Frobenius CStarAlgebra
variable {d : ℕ} {A B : Type} [CStarAlgebra A] [CStarAlgebra B]
    [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B]
    (p : B ≃⋆ₐ[ℂ] Mat A d)
    (θ : A →ₚ[ℂ] ℂ) (τ : B →ₚ[ℂ] ℂ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (hdec : ∀ z, (d:ℝ) * (τ z).re = ∑ i, (θ (p z i i)).re)
    (D : GlobalCritical.Data)
    {R : Fin 4 → B} {r : Fin 4 → Band.Mat d}
    {w : Fin d → Fin 4 → Band.Mat d} {g : Fin d → V d}

def physicalGrad (r : Fin 4 → Band.Mat d) (i : Fin 4) :=
  (∑ j, r j) - D.z • (1 : Band.Mat d) + D.b i • 1 + ∑ j, D.c i j • r j

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
theorem physicalGrad_map (hR : ∀ i, p (R i) = tensor (r i) 1) (i : Fin 4) :
    p (({D with g := fun _ => 0} : GlobalCritical.Data).grad R i) =
      tensor (physicalGrad D r i) 1 := by
  have hsm (a : ℝ) (x : B) : p (a • x) = a • p x := by
    rw [← Complex.coe_smul,map_smul,Complex.coe_smul]
  simp only [GlobalCritical.Data.grad,GlobalCritical.Data.residual,cfc_const_zero,
    add_zero,map_add,map_sub,map_sum,hsm,map_one,hR]
  ext j k
  by_cases h : j = k <;>
    simp [physicalGrad,Matrix.sum_apply,h,add_smul,sub_smul,Finset.sum_smul,smul_smul]

omit [PartialOrder B] [StarOrderedRing B] in
theorem tangent_trial (Q : Fin d → A) (hq : ∀ i, IsStarProjection (Q i))
    (hR : ∀ i, p (R i) = tensor (r i) 1)
    (hw : ∀ k i, r i * w k i + w k i * r i = w k i)
    (ha : ∀ k i, (w k i).transpose = w k i)
    {C : ℝ} (hC : ∀ i, packBound (fun k => w k i) ≤ C) :
    TangentBound R (trial p (center Q) w) C where
  sa i := by
    unfold IsSelfAdjoint trial
    rw [←map_star]
    apply congrArg p.symm
    change star (∑ k, tensor (w k i) (center Q k)) = ∑ k, tensor (w k i) (center Q k)
    simp only [star_sum,tensor_star,ha,fun k => (center_star hq k).star_eq]
  eqn i := by rw [add_comm,trial_tangent p _ hw hR]
  norm i := (pack_norm_le p _ _ hq).trans (hC i)

def trialError (d : ℕ) (C N δ α t : ℝ) :=
  (d:ℝ) * (4 * (N*C^2*t + δ*C)) + (d:ℝ) * (8*α*C*C)

structure PhysicalTest (D : GlobalCritical.Data) (r : Fin 4 → Band.Mat d)
    (w : Fin d → Fin 4 → Band.Mat d) (H : V d →L[ℝ] V d) (g : Fin d → V d)
    (C N δ : ℝ) : Prop where
  hs : ∀ i j, D.c i j = D.c j i
  hr : ∀ i, r i * r i = r i
  hw : ∀ k i, r i * w k i + w k i * r i = w k i
  ha : ∀ k i, (w k i).transpose = w k i
  hH : IsUnit H
  hsum : ∀ k, ∑ i, w k i = (riesz H g k).val
  hC : ∀ i, packBound (fun k => w k i) ≤ C
  he : ∀ i, packBound (tangential r (remainder D.c r (physicalGrad D r) w g) i) ≤ δ
  hn : ∀ i, let M := remainder D.c r (physicalGrad D r) w g
            packBound (M i - tangential r M i) ≤ N
  hN : 0 ≤ N

include cyc hdec in
theorem TrialEstimate.ofPhysical [Nontrivial B] (hτ : τ 1 = 1)
    (q : B ≃⋆ₐ[ℂ] Mat A d) (hdiag : ∀ Y i, q Y i i = read (probe g i) (p Y))
    (hR : ∀ i, p (R i) = tensor (r i) 1) (hr : Projections R)
    (Q : Fin d → A) (hq : ∀ i, IsStarProjection (Q i))
    {H : V d →L[ℝ] V d} {C N δ α t : ℝ}
    (h : PhysicalTest D r w H g C N δ)
    (hα : ‖cfc D.g (∑ j, R j)‖ ≤ α) (ht : 0 < t) :
    TrialEstimate θ τ q H g Q D R C t (trialError d C N δ α t) := by
  let D₀ : GlobalCritical.Data := {D with g := fun _ => 0}
  let W := trial p (center Q) w
  have hW := tangent_trial p Q hq hR h.hw h.ha h.hC
  have hb (i) : two τ (W i) ≤ C :=
    (two_le_op τ cyc hτ (W i)).trans (hW.norm i)
  have hg := physicalGrad_map p D hR
  have hc : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨W,hW,?_,trial_read p (center Q) θ q H g hdiag h.hsum,?_⟩
  · have h₀ := trial_square p θ τ cyc hdec D₀ Q hq hτ h.hs hR hg h.hr hr H h.hH
      g h.hw h.hsum hW.norm h.he
    have h₁ := mul_le_mul_of_nonneg_left
      (abs_le.mp (D.bilin_zero_g_bound τ cyc hr hα hb hb)).2 hd
    have h₂ := mul_nonneg hd (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
      (mul_nonneg (mul_nonneg h.hN (sq_nonneg C)) ht.le))
    unfold trialError
    change (d:ℝ) * D₀.bilin τ R W W ≤ _ at h₀
    change (d:ℝ) * (D.bilin τ R W W - D₀.bilin τ R W W) ≤ _ at h₁
    linarith only [h₀,h₁,h₂]
  · intro P hp hv
    let Z := t⁻¹ • (P-R)
    have hz (i) : two τ (Z i) ≤ C := by
      change ‖τ.toPreGNS (t⁻¹ • (P i - R i))‖ ≤ C
      rw [←Complex.coe_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht,mul_comm]
      exact hv i
    have h₀ := trial_mixed p θ τ cyc hdec D₀ Q hq hτ h.hs hR hg h.hr hr g q hdiag
      w P hp ht hv h.he h.hn
    have h₁ := mul_le_mul_of_nonneg_left
      (abs_le.mp (D.bilin_zero_g_bound τ cyc hr hα hb hz)).1 hd
    change pair θ (center Q) (fun i => q (∑ j, Z j) i i) ≤ (d:ℝ) * D₀.bilin τ R W Z + _ at h₀
    change (d:ℝ) * _ ≤ (d:ℝ) * (D.bilin τ R W Z - D₀.bilin τ R W Z) at h₁
    change pair θ (center Q) (fun i => q (∑ j, Z j) i i) ≤ (d:ℝ) * D.bilin τ R W Z + _
    unfold trialError
    linarith only [h₀,h₁]

end SynchronousBinary.Tsirelson.Response.Lift
