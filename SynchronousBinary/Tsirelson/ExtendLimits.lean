import SynchronousBinary.Tsirelson.ExtendGeometry
import Mathlib.Analysis.SpecificLimits.Basic

/-! Section 17.1. Passing from a group dense in the unitary group for
the tracial distance to every unitary. Completeness is needed only on
the bounded set of images, not on the whole algebra. -/
noncomputable section
set_option autoImplicit false
namespace SynchronousBinary.Tsirelson.Extend
open Filter
open scoped Topology

variable {A B H K Γ : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [Group Γ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {τ : A →ₗ[ℂ] ℂ} {θ : B →ₗ[ℂ] ℂ}
    {ι : A →ₗ[ℂ] H} {κ : B →ₗ[ℂ] K}
    (ga : Geometry τ ι) (gb : Geometry θ κ)
    (ρ : Γ →* unitary A) (V : Γ →* unitary B)
    (ht : ∀ u, θ (V u).val = τ (ρ u).val)

include ga gb ht in
theorem dist_transfer (u v : Γ) :
    dist (κ (V u).val) (κ (V v).val) = dist (ι (ρ u).val) (ι (ρ v).val) := by
  have hg (s t : Γ) : θ (star (V s).val * (V t).val) = τ (star (ρ s).val * (ρ t).val) := by
    have h := ht (s⁻¹ * t)
    rw [map_mul, map_mul, map_inv, map_inv] at h
    exact h
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [ga.dist_sq, gb.dist_sq]
  simp only [star_sub, sub_mul, mul_sub, map_sub, hg]

include ga in
/-- A unitary in the source is a two-norm limit of the given group. -/
theorem approximants
    (hρ : ∀ u : unitary A, ∀ ε : ℝ, 0 < ε → ∃ g : Γ,
      (τ (star (u.val - (ρ g).val) * (u.val - (ρ g).val))).re < ε)
    (u : unitary A) :
    ∃ p : ℕ → Γ, Tendsto (fun n => ι (ρ (p n)).val) atTop (𝓝 (ι u.val)) := by
  have he (n : ℕ) : ∃ s : Γ, dist (ι (ρ s).val) (ι u.val) < 1 / ((n : ℝ) + 1) := by
    obtain ⟨s, hs⟩ := hρ u ((1 / ((n : ℝ) + 1))^2) (by positivity)
    refine ⟨s, ?_⟩
    rw [dist_comm, ← sq_lt_sq₀ dist_nonneg (by positivity : 0 ≤ 1 / ((n : ℝ) + 1)), ga.dist_sq]
    exact hs
  choose p hp using he
  refine ⟨p, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg) (fun n => (hp n).le)

include ga gb ht in
/-- Extension of the representation as a map to the target algebra.
The unit, product, star and trace identities follow by taking limits. -/
theorem unitary_extension (hκ : Function.Injective κ)
    (hc : ∀ v : ℕ → unitary B, CauchySeq (fun n => κ (v n).val) →
      ∃ b : B, Tendsto (fun n => κ (v n).val) atTop (𝓝 (κ b)))
    (hρ : ∀ u : unitary A, ∀ ε : ℝ, 0 < ε → ∃ g : Γ,
      (τ (star (u.val - (ρ g).val) * (u.val - (ρ g).val))).re < ε) :
    ∃ f : unitary A → B, f 1 = 1 ∧ (∀ u v, f (u*v) = f u * f v) ∧
      (∀ u, f (star u) = star (f u)) ∧ (∀ u, θ (f u) = τ u.val) ∧
      ∀ s, f (ρ s) = (V s).val := by
  choose p hp using approximants ga ρ hρ
  have he := dist_transfer ga gb ρ V ht
  have hlim (u : unitary A) :
      ∃ b : B, Tendsto (fun n => κ (V (p u n)).val) atTop (𝓝 (κ b)) := by
    apply hc (fun n => V (p u n))
    rw [Metric.cauchySeq_iff]
    simp only [he]
    exact Metric.cauchySeq_iff.mp (hp u).cauchySeq
  choose f hf using hlim
  have huniq (u : unitary A) (b : B) (q : ℕ → Γ)
      (hq : Tendsto (fun n => ι (ρ (q n)).val) atTop (𝓝 (ι u.val)))
      (hb : Tendsto (fun n => κ (V (q n)).val) atTop (𝓝 (κ b))) : f u = b := by
    apply hκ
    apply dist_eq_zero.mp
    have h := tendsto_nhds_unique_of_eventuallyEq ((hf u).dist hb)
      ((hp u).dist hq) (Eventually.of_forall (fun n => he (p u n) (q n)))
    exact h.trans (dist_self _)
  have hres (s : Γ) : f (ρ s) = (V s).val :=
    huniq (ρ s) (V s).val (fun _ => s) tendsto_const_nhds tendsto_const_nhds
  refine ⟨f, ?_, ?_, ?_, ?_, hres⟩
  · have h := hres 1
    rw [map_one, map_one] at h
    exact h
  · intro u v
    apply huniq (u*v) _ (fun n => p u n * p v n)
    · simp only [map_mul]
      exact ga.tendsto_mul (v := fun n => (ρ (p u n)).val) (w := fun n => ρ (p v n))
        (hp u) (hp v)
    · simp only [map_mul]
      exact gb.tendsto_mul (v := fun n => (V (p u n)).val) (w := fun n => V (p v n))
        (hf u) (hf v)
  · intro u
    apply huniq (star u) _ (fun n => (p u n)⁻¹)
    · simp only [map_inv]
      exact ga.tendsto_star (v := fun n => (ρ (p u n)).val) (hp u)
    · simp only [map_inv]
      exact gb.tendsto_star (v := fun n => (V (p u n)).val) (hf u)
  · intro u
    exact tendsto_nhds_unique_of_eventuallyEq (gb.tendsto_trace (hf u))
      (ga.tendsto_trace (hp u)) (Eventually.of_forall fun n => ht (p u n))

end SynchronousBinary.Tsirelson.Extend
