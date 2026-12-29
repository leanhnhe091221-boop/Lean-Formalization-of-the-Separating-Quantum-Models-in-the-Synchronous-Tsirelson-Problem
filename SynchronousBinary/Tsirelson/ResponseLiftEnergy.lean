import SynchronousBinary.Tsirelson.ResponseLiftPair
import SynchronousBinary.Tsirelson.ResponseTrialBound

/-! The mixed and diagonal Hessian terms of (12.6), with explicit errors
for a varying anchor. Only the tangential part of the duality defect
requires a small norm. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Response.Lift
open GlobalCritical
open Phys (V amp riesz response bilinearLift)
open scoped ComplexOrder Matrix.Norms.Frobenius
variable {d : ℕ} {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [PartialOrder A] [PartialOrder B]
    (p : B ≃⋆ₐ[ℂ] Mat A d) (b : Fin d → A)
    (θ : A →ₚ[ℂ] ℂ) (τ : B →ₚ[ℂ] ℂ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (hdec : ∀ z, (d:ℝ) * (τ z).re = ∑ i, (θ (p z i i)).re)
    (D : GlobalCritical.Data)
    {R : Fin 4 → B} {r G : Fin 4 → Band.Mat d}
    {w : Fin d → Fin 4 → Band.Mat d} {g : Fin d → V d}

include hdec in
lemma probe_trace (g : Fin d → V d) (Y : B) :
    (d:ℝ) * (τ (p.symm (pack b (probe g)) * Y)).re =
    pair θ b (fun i => read (probe g i) (p Y)) := by
  rw [hdec,map_mul,p.apply_symm_apply]
  have he := trace_tensor_sum θ (probe g) b (p Y)
  rw [trace,Matrix.trace,map_sum,Complex.re_sum] at he
  exact he

def component (M : Fin 4 → Fin d → Band.Mat d) (i : Fin 4) :=
  p.symm (pack b (M i))

include hdec cyc in
lemma trial_difference (hs : ∀ i j, D.c i j = D.c j i)
    (hR : ∀ i, p (R i) = tensor (r i) 1) (hG : ∀ i, p (D.grad R i) = tensor (G i) 1)
    (w : Fin d → Fin 4 → Band.Mat d) (g : Fin d → V d) (Z : Fin 4 → B) :
    (d:ℝ) * D.bilin τ R (trial p b w) Z -
      pair θ b (fun i => read (probe g i) (p (∑ j, Z j))) =
    d * ∑ i, (τ (component p b (remainder D.c r G w g) i * Z i)).re := by
  rw [←probe_trace p b θ τ hdec,bilin_action τ cyc D hs,←mul_sub,Finset.mul_sum,map_sum,
    Complex.re_sum,←Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : action D.c R (D.grad R) (trial p b w) i - p.symm (pack b (probe g)) =
      component p b (remainder D.c r G w g) i := by
    apply_fun p
    · rw [map_sub,map_action_pack D p hR hG (fun i => map_trial p b i),
        p.apply_symm_apply,component,p.apply_symm_apply,←map_sub]
      rfl
  rw [←Complex.sub_re,←map_sub,←sub_mul,he]

omit [PartialOrder A] [PartialOrder B] in
lemma commute_component (hR : ∀ i, p (R i) = tensor (r i) 1)
    (hr : ∀ i, r i*r i = r i) (M : Fin 4 → Fin d → Band.Mat d) (i : Fin 4) :
    Commute (component p b M i - component p b (tangential r M) i) (R i) := by
  let X := component p b M i - component p b (tangential r M) i
  refine p.injective (show p (X*R i) = p (R i*X) from ?_)
  unfold X component
  rw [map_mul,map_mul,map_sub,p.apply_symm_apply,p.apply_symm_apply,hR,←map_sub]
  exact (pack_commute b _ (r i) (fun k => normal_commute (Z:=M i k) (hr i))).eq

omit [PartialOrder B] in
lemma trial_read (q : B ≃⋆ₐ[ℂ] Mat A d) (H : V d →L[ℝ] V d) (g : Fin d → V d)
    (hdiag : ∀ Y i, q Y i i = read (probe g i) (p Y))
    (hs : ∀ k, ∑ i, w k i = (riesz H g k).val) :
    pair θ b (fun i => read (g i).val (amp (riesz H g) b)) =
      pair θ b (fun i => q (∑ j, trial p b w j) i i) := by
  congr 1
  funext i
  rw [hdiag,trial_sum p b H g hs,probe_read _ _ (Phys.amp_traceless _ _)]

variable [StarOrderedRing B]

include cyc in
lemma two_le_op (hτ : τ 1 = 1) (Z : B) : two τ Z ≤ ‖Z‖ := by
  have h := TracialGNS.preGNS_norm_mul_right τ cyc Z 1
  have he : ‖τ.toPreGNS 1‖ = 1 := by
    simp [PositiveLinearMap.preGNS_norm_def,hτ]
  simpa only [one_mul,he,mul_one] using h

include cyc in
lemma mixed_step [Nontrivial B] (hτ : τ 1 = 1)
    {P R U V : B} (hp : IsStarProjection P) (hr : IsStarProjection R)
    (hc : Commute (U-V) R)
    {N δ u : ℝ} (hn : ‖U-V‖ ≤ N) (he : ‖V‖ ≤ δ) (hv : two τ (P-R) ≤ u) :
    |(τ (U*(P-R))).re| ≤ N * u^2 + δ * u := by
  have hx := trace_first_bound τ cyc hp hr hc
  have hy := trace_pair_bound τ cyc V (P-R)
  calc
    _ = |(τ ((U-V)*(P-R))).re + (τ (V*(P-R))).re| := by
        rw [sub_mul,map_sub,Complex.sub_re,sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans <| add_le_add
      (hx.trans <| mul_le_mul hn (pow_le_pow_left₀ (norm_nonneg _) hv 2)
        (sq_nonneg _) ((norm_nonneg _).trans hn))
      (hy.trans <| mul_le_mul ((two_le_op τ cyc hτ V).trans he) hv
        (norm_nonneg _) ((norm_nonneg _).trans he))

lemma four_bound (x : Fin 4 → ℝ) (e : ℝ) (he : ∀ i, |x i| ≤ e) :
    |(d:ℝ) * ∑ i, x i| ≤ d * (4 * e) := by
  rw [abs_mul,Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he i)).trans (by simp)

variable [StarOrderedRing A] (Q : Fin d → A) (hq : ∀ i, IsStarProjection (Q i))

include cyc hdec hq in
theorem trial_square (hτ : τ 1 = 1) (hs : ∀ i j, D.c i j = D.c j i)
    (hR : ∀ i, p (R i) = tensor (r i) 1) (hG : ∀ i, p (D.grad R i) = tensor (G i) 1)
    (hr : ∀ i, r i * r i = r i) (hp : ∀ i, IsStarProjection (R i))
    (H : V d →L[ℝ] V d) (hH : IsUnit H) (g : Fin d → V d)
    (hw : ∀ k i, r i * w k i + w k i * r i = w k i)
    (hsum : ∀ k, ∑ i, w k i = (riesz H g k).val)
    {C δ : ℝ} (hC : ∀ i, ‖trial p (center Q) w i‖ ≤ C)
    (he : ∀ i, packBound (tangential r (remainder D.c r G w g) i) ≤ δ) :
    (d:ℝ) * D.bilin τ R (trial p (center Q) w) (trial p (center Q) w) ≤
      bilinearLift H θ (amp (riesz H g) (center Q)) (amp (riesz H g) (center Q)) +
      d * (4 * (δ * C)) := by
  let b := center Q
  let W := trial p b w
  let M := remainder D.c r G w g
  let U := component p b M
  let V := component p b (tangential r M)
  have ha (i) : |(τ (U i * W i)).re| ≤ δ * C := by
    have hv := vanish_tangent τ cyc (hp i).isIdempotentElem.eq
      (commute_component p b hR hr M i) (trial_tangent p b hw hR i)
    rw [sub_mul,map_sub,sub_eq_zero] at hv
    change τ (U i * W i) = τ (V i * W i) at hv
    rw [hv]
    have hv' := (two_le_op τ cyc hτ (V i)).trans ((pack_norm_le p _ Q hq).trans (he i))
    exact (trace_pair_bound τ cyc _ _).trans <| mul_le_mul hv'
      ((two_le_op τ cyc hτ (W i)).trans (hC i)) (norm_nonneg _) ((norm_nonneg _).trans hv')
  have hh := trial_difference p b θ τ cyc hdec D hs hR hG w g W
  rw [show p (∑ j, W j) = amp (riesz H g) b from trial_sum p b H g hsum] at hh
  simp only [probe_read _ _ (Phys.amp_traceless _ _)] at hh
  rw [Phys.bilinear_riesz H θ hH]
  exact sub_le_iff_le_add'.mp (hh.le.trans <| (le_abs_self _).trans <| four_bound _ (δ*C) ha)

include cyc hdec hq in
theorem trial_mixed [Nontrivial B] (hτ : τ 1 = 1) (hs : ∀ i j, D.c i j = D.c j i)
    (hR : ∀ i, p (R i) = tensor (r i) 1) (hG : ∀ i, p (D.grad R i) = tensor (G i) 1)
    (hr : ∀ i, r i * r i = r i) (hp : ∀ i, IsStarProjection (R i))
    (g : Fin d → V d) (q : B ≃⋆ₐ[ℂ] Mat A d)
    (hdiag : ∀ Y i, q Y i i = read (probe g i) (p Y))
    (w : Fin d → Fin 4 → Band.Mat d) (P : Fin 4 → B) (hP : ∀ i, IsStarProjection (P i))
    {C δ N t : ℝ} (ht : 0 < t) (hC : ∀ i, two τ (P i - R i) ≤ C*t)
    (he : ∀ i, packBound (tangential r (remainder D.c r G w g) i) ≤ δ)
    (hn : ∀ i, packBound (remainder D.c r G w g i - tangential r (remainder D.c r G w g) i) ≤ N) :
    let V := t⁻¹ • (P-R)
    pair θ (center Q) (fun i => q (∑ j, V j) i i) ≤
      (d:ℝ) * D.bilin τ R (trial p (center Q) w) V + d * (4 * (N * C^2 * t + δ*C)) := by
  let b := center Q
  let M := remainder D.c r G w g
  let U := component p b M
  let V := component p b (tangential r M)
  let Z := t⁻¹ • (P-R)
  have ha (i) : |(τ (U i * Z i)).re| ≤ N * C^2 * t + δ * C := by
    have hn' : ‖U i - V i‖ ≤ N := by
      unfold U V component
      rw [← map_sub,← map_sub]
      exact (pack_norm_le p _ Q hq).trans (hn i)
    have he' : ‖V i‖ ≤ δ := (pack_norm_le p _ Q hq).trans (he i)
    have hx := mixed_step τ cyc hτ (hP i) (hp i) (commute_component p b hR hr M i)
      hn' he' (hC i)
    change |(τ (U i * (t⁻¹ • (P i - R i)))).re| ≤ _
    rw [mul_smul_comm,GlobalCritical.Data.real_smul,abs_mul,abs_of_pos (inv_pos.mpr ht),
      inv_mul_le_iff₀ ht]
    exact hx.trans (by ring_nf; exact le_rfl)
  have hh := trial_difference p b θ τ cyc hdec D hs hR hG w g Z
  dsimp only
  simp only [hdiag]
  apply sub_le_iff_le_add'.mp
  rw [←neg_sub,hh]
  exact (neg_le_abs _).trans (four_bound _ _ ha)

end SynchronousBinary.Tsirelson.Response.Lift
