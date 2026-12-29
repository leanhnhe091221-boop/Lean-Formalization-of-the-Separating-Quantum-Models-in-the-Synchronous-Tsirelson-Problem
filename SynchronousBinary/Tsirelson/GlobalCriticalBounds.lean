import SynchronousBinary.Tsirelson.GlobalCriticalScore

/-! Lemma 12.2. Uniform quadratic error estimates. Smallness of the
gradient is measured in the ambient operator norm. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open scoped ComplexOrder CStarAlgebra
open Rigid Rigid.LinearRepair TracialGNS TracialUltrapower
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (τ : B →ₚ[ℂ] ℂ)
namespace Data
open SmoothTrace
variable (D : Data) {δ : ℝ} (cyc : ∀ a b, τ (a*b) = τ (b*a))

include cyc

lemma quad_bound (hδ : 0 ≤ δ) (hD : D.Regular δ) (P R : Fin 4 → B) :
    |D.quad τ (P-R)| ≤ δ * dist₁ τ P R ^ 2 := by
  rw [_root_.sq,dist₁,Finset.sum_mul,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hD.small i j) (trace_pair_bound τ cyc _ _) (abs_nonneg _) hδ

lemma tail_bound (hδ : 0 ≤ δ) (hD : D.Regular δ)
    {P R : Fin 4 → B} (hp : Projections P) (hr : Projections R) :
    |D.tail τ P R| ≤ δ * dist₁ τ P R ^ 2 := by
  apply (SmoothTrace.remainder τ cyc (sum_sa hp) (sum_sa hr)
    (sum_spectrum hp) (sum_spectrum hr) hD.cf hD.cg hD.remainder).trans
  apply mul_le_mul_of_nonneg_left _ hδ
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← Finset.sum_sub_distrib]
  exact two_sum τ _

lemma linear_bound [Nontrivial B] (hδ : 0 ≤ δ) {P R : Fin 4 → B}
    (hp : Projections P) (hr : Projections R) (hc : ∀ i, Commute (D.grad R i) (R i))
    (hg : ∀ i, ‖D.grad R i‖ ≤ δ) :
    |(∑ i, (τ (D.grad R i * (P i-R i))).re)| ≤ δ * dist₁ τ P R ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (dist₁_bounds τ P R).1 hδ)
  rw [distSq, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (trace_first_bound τ cyc (hp i) (hr i) (hc i)).trans
      (mul_le_mul_of_nonneg_right (hg i) (sq_nonneg _)))

lemma dominates [Nontrivial B] (hδ : 0 ≤ δ) (hD : D.Regular δ)
    {R : Fin 4 → B} (hr : Projections R) (hc : ∀ i, Commute (D.grad R i) (R i))
    (hg : ∀ i, ‖D.grad R i‖ ≤ δ) :
    Dominates τ (D.energy τ) R δ := by
  intro P hp
  rw [expansion τ D cyc hD.symm P R hp hr]
  linarith only [(abs_le.mp (linear_bound τ D cyc hδ hp hr hc hg)).1,
    (abs_le.mp (quad_bound τ D cyc hδ hD P R)).1,
    (abs_le.mp (tail_bound τ D cyc hδ hD hp hr)).1,
    mul_nonneg hδ (sq_nonneg (dist₁ τ P R))]

end Data

end SynchronousBinary.Tsirelson.GlobalCritical
