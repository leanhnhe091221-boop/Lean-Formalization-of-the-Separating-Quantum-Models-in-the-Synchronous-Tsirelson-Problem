import SynchronousBinary.Tsirelson.ContrastEnergy

/-! Quantitative continuity of the quadratic form in §12.3. The constants
are independent of both the ambient dimension and the operator norms of
the displacements. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open scoped ComplexOrder CStarAlgebra
open Rigid Rigid.LinearRepair TracialGNS TracialUltrapower
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (τ : B →ₚ[ℂ] ℂ)

theorem sum_two_le {u : ℝ} {U : Fin 4 → B} (h : ∀ i, two τ (U i) ≤ u) :
    two τ (∑ i, U i) ≤ 4 * u :=
  (two_sum τ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans (by simp))

namespace Data
variable (D : Data)
open SmoothTrace

theorem bilin_bound [Nontrivial B] (cyc : ∀ a b, τ (a*b) = τ (b*a))
    {R U V : Fin 4 → B} (hr : Projections R)
    (hc : ∀ i j, |D.c i j| ≤ 1) (hg : ∀ i, ‖D.grad R i‖ ≤ 1)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hU : ∀ i, two τ (U i) ≤ u) (hV : ∀ i, two τ (V i) ≤ v) :
    |D.bilin τ R U V| ≤ 56 * u * v := by
  have h₁ : |(τ ((∑ i, U i) * (∑ i, V i))).re| ≤ (4*u) * (4*v) :=
    (trace_pair_bound τ cyc _ _).trans
      (mul_le_mul (sum_two_le τ hU) (sum_two_le τ hV) (norm_nonneg _) (by positivity))
  have h₂ : |∑ i, ∑ j, D.c i j * (τ (U i * V j)).re| ≤ 4 * (4 * (u*v)) := by
    have h (i j) : |D.c i j * (τ (U i * V j)).re| ≤ u*v := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hc i j)).trans
        ((trace_pair_bound τ cyc _ _).trans (mul_le_mul (hU i) (hV j) (norm_nonneg _) hu))
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun j _ => h i j)))).trans ?_)
    simp
  have h₃ : |∑ i, (τ (D.grad R i * (1-R i-R i) * (U i * V i + V i * U i))).re| ≤
      4 * (3*u*v + 3*v*u) := by
    have h (i : Fin 4) : |(τ (D.grad R i * (1-R i-R i) * (U i * V i + V i * U i))).re|
        ≤ 3*u*v + 3*v*u := by
      let A := D.grad R i * (1-R i-R i)
      have ha : ‖A‖ ≤ 3 := by
        apply (norm_mul_le _ _).trans
        apply (mul_le_of_le_one_left (norm_nonneg _) (hg i)).trans
        have hb : ‖(1:B)‖ ≤ 1 := le_of_eq norm_one
        have hy : ‖R i‖ ≤ 1 := (hr i).norm_le _
        linarith only [hb, hy, norm_sub_le (1:B) (R i), norm_sub_le (1-R i) (R i)]
      have hb (x y : B) : |(τ (A * (x*y))).re| ≤ 3 * two τ x * two τ y := by
        rw [← mul_assoc]
        exact (trace_pair_bound τ cyc _ _).trans (mul_le_mul_of_nonneg_right
          ((traceTwoNorm_mul_left τ _ _).trans
            (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) (norm_nonneg _))
      rw [mul_add, map_add, Complex.add_re]
      exact (abs_add_le _ _).trans (add_le_add
        ((hb _ _).trans (mul_le_mul (by gcongr; exact hU i) (hV i) (norm_nonneg _) (by positivity)))
        ((hb _ _).trans (mul_le_mul (by gcongr; exact hV i) (hU i) (norm_nonneg _) (by positivity))))
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun i _ => h i)).trans (by simp [mul_add]))
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    h₃).trans (le_of_eq (by ring)))

/-- The spectral remainder coefficient γ tends to zero independently of
the quadratic coefficients, which are only required to be bounded. -/
structure Control (R : Fin 4 → B) (γ : ℝ) : Prop where
  proj : Projections R
  comm : ∀ i, Commute (D.grad R i) (R i)
  symm : ∀ i j, D.c i j = D.c j i
  small : ∀ i j, |D.c i j| ≤ 1
  grad : ∀ i, ‖D.grad R i‖ ≤ 1
  cf : ContinuousOn D.f Interval
  cg : ContinuousOn D.g Interval
  nonneg : 0 ≤ γ
  remainder : ∀ s ∈ Interval, ∀ t ∈ Interval,
    |D.f t - D.f s - D.g s * (t-s)| ≤ γ * (t-s)^2

variable {D} {R : Fin 4 → B} {γ : ℝ}

theorem Control.energy_bound [Nontrivial B] (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (h : D.Control R γ) {Z Y : Fin 4 → B} (hz : Projections Z)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hZ : ∀ i, two τ (Z i-R i) ≤ u)
    (hY : ∀ i, two τ (Y i) ≤ u) (hE : ∀ i, two τ (Z i-R i-Y i) ≤ v) :
    |D.energy τ Z - D.energy τ R - D.bilin τ R Y Y / 2| ≤
      56 * u * v + γ * (4 * u)^2 := by
  have h₁ := D.bilin_bound τ cyc h.proj h.small h.grad hv hu
    (U := Z-R-Y) (V := Z-R) hE hZ
  have h₂ := D.bilin_bound τ cyc h.proj h.small h.grad hv hu
    (U := Z-R-Y) (V := Y) hE hY
  rw [bilin_sub, D.bilin_symm τ cyc h.symm R Y (Z-R)] at h₁
  rw [bilin_sub] at h₂
  have h₃ : |D.tail τ Z R| ≤ γ * (4*u)^2 := by
    refine (SmoothTrace.remainder τ cyc (sum_sa hz) (sum_sa h.proj)
      (sum_spectrum hz) (sum_spectrum h.proj) h.cf h.cg h.remainder).trans ?_
    rw [← Finset.sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (sum_two_le τ hZ) 2) h.nonneg
  rw [D.stationary_energy τ cyc h.symm _ _ hz h.proj h.comm,abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,
    (abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

end Data
end SynchronousBinary.Tsirelson.GlobalCritical

