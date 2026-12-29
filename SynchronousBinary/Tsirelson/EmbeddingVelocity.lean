import SynchronousBinary.Tsirelson.GlobalCriticalSection
import SynchronousBinary.Tsirelson.EmbeddingExperiment
import SynchronousBinary.Tsirelson.EmbeddingTracialWave

/-! §12.2. A uniform velocity bound after conjugating the actual
finite-dimensional near minimizer. The estimate does not require
the infimum of the squared distance to be attained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson.Response
open MatrixAnalysis Rigid.LinearRepair GlobalCritical
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
variable {d : ℕ} {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (cyc : ∀ x y, τ (x*y) = τ (y*x)) (hτ : τ 1 = 1)

include cyc in
omit [StarOrderedRing A] in
theorem threshold_invariant (q : Objective) :
    Invariant (Threshold.thresholdScore τ q.C q.b q.a q.y) := by
  intro P hp u
  have hs : (∑ i, GlobalCritical.rotate u P i) = GlobalCritical.act u (∑ i, P i) := by
    simp only [GlobalCritical.rotate,GlobalCritical.act,Finset.mul_sum,Finset.sum_mul]
  have hc (y : ℝ) : τ ((∑ i, GlobalCritical.rotate u P i) - y • (1:A))⁺ =
      τ ((∑ i, P i) - y • (1:A))⁺ := by
    rw [Threshold.shifted_positive_eq _ (GlobalCritical.Data.sum_sa (rotate_proj u hp)),
      Threshold.shifted_positive_eq _ (GlobalCritical.Data.sum_sa hp),hs]
    exact SmoothTrace.conjugate τ cyc u _ _ (GlobalCritical.Data.sum_sa hp) (by fun_prop)
  simp only [Threshold.thresholdScore,Threshold.baseScore,Threshold.penalty,hc]
  simp only [GlobalCritical.rotate,← act_mul,trace_act τ cyc]

def velocityConstant (c : ℝ) : ℝ := (24+4*c)/c + 1

theorem velocityConstant_pos {c : ℝ} (hc : 0 < c) : 0 < velocityConstant c := by
  unfold velocityConstant
  positivity

theorem velocity_quadratic {c t h : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hb : c*h^2 ≤ 12*t*h + (12+4*c)*t^2) : h ≤ velocityConstant c * t := by
  by_contra! hgt
  have hth : t < h := by
    unfold velocityConstant at hgt
    linarith only [hgt,show 0 < (24+4*c)/c * t by positivity]
  have hlin : (24+4*c)*t < c*h := by
    have hh := mul_lt_mul_of_pos_left hgt hc
    rw [velocityConstant,← mul_assoc,mul_add,mul_div_cancel₀ _ hc.ne',mul_one] at hh
    linarith only [hh,mul_pos hc ht]
  linarith only [hb,mul_lt_mul_of_pos_right hlin (ht.trans hth),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hth.le ht.le)
      (by positivity : 0 ≤ 12+4*c)]

include cyc hτ in
theorem velocity {c t a : ℝ} (hc : 0 < c) (ht : 0 < t) (q : Objective)
    {R : Fin 4 → A} (hr : Projections R) {H : (Fin 4 → A) → ℝ}
    (hco : Coercive τ H R c) (hinv : Invariant H)
    (f : ℝ → ℝ) (hlip : ∀ x y, |f x - f y| ≤ 3*t*|x-y|)
    (hbridge : ∀ P, Projections P →
      |Threshold.thresholdScore τ q.C q.b q.a q.y P -
        (H P + (τ (cfc f (∑ i, P i))).re + a)| ≤ t^2)
    (P : Fin 4 → A) (hp : Projections P)
    (hnear : Threshold.thresholdScore τ q.C q.b q.a q.y P ≤
      Threshold.thresholdScore τ q.C q.b q.a q.y R + t^2) :
    ∃ u : unitary A, let T := GlobalCritical.rotate u P
                    Projections T ∧
                    Threshold.thresholdScore τ q.C q.b q.a q.y T =
                      Threshold.thresholdScore τ q.C q.b q.a q.y P ∧
                    dist₁ τ T R ≤ velocityConstant c * t := by
  have hi : sInf (Set.range (fun u : unitary A => distSq τ P (GlobalCritical.rotate u R))) <
      orbitSq τ P R + t^2 := lt_add_of_pos_right _ (sq_pos_of_pos ht)
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hi
  let T := GlobalCritical.rotate (star u) P
  have ht' : Projections T := rotate_proj _ hp
  have hq := threshold_invariant τ cyc q P hp (star u)
  refine ⟨star u,ht',hq,?_⟩
  have hh : H T = H P := hinv P hp _
  have hb : c * distSq τ T R ≤ H T - H R + c*t^2 := by
    rw [show distSq τ T R = _ from distSq_rotate τ cyc P R u,hh]
    linarith only [hco P hp,mul_le_mul_of_nonneg_left hu.le hc.le]
  have hl := tracial_lipschitz τ cyc hτ _ _ (GlobalCritical.Data.sum_sa ht')
    (GlobalCritical.Data.sum_sa hr) f _ (by positivity : 0 ≤ 3*t) hlip
  have hsum : ‖τ.toPreGNS ((∑ i, T i) - ∑ i, R i)‖ ≤ dist₁ τ T R := by
    rw [← Finset.sum_sub_distrib]
    exact GlobalCritical.two_sum τ (fun i => T i - R i)
  apply velocity_quadratic hc ht
  change c*(dist₁ τ T R)^2 ≤ _
  have hcost : H T - H R ≤ 3*t*dist₁ τ T R + 3*t^2 := by
    change Threshold.thresholdScore τ q.C q.b q.a q.y T = _ at hq
    linarith only [hq,hnear,(abs_le.mp (hbridge T ht')).1,(abs_le.mp (hbridge R hr)).2,
      (abs_le.mp (hl.trans (mul_le_mul_of_nonneg_left hsum (by positivity)))).1]
  linarith only [hb,hcost,mul_le_mul_of_nonneg_left (dist₁_bounds τ T R).2 hc.le]

end SynchronousBinary.Tsirelson.Response
