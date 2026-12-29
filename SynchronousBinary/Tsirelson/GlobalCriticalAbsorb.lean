import SynchronousBinary.Tsirelson.GlobalCriticalMoving

/-! Lemma 12.2. Absorption directly at the infimum of squared distances.
This also treats a nonclosed orbit with infimum zero. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open scoped ComplexOrder CStarAlgebra
open Rigid Rigid.LinearRepair TracialGNS TracialUltrapower
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (τ : B →ₚ[ℂ] ℂ)

def Coercive (H : (Fin 4 → B) → ℝ) (R : Fin 4 → B) (c : ℝ) : Prop :=
  ∀ P, Projections P → c * orbitSq τ P R ≤ H P - H R

def Dominates (H : (Fin 4 → B) → ℝ) (R : Fin 4 → B) (δ : ℝ) : Prop :=
  ∀ P, Projections P →
    two τ ((∑ i, P i) - ∑ i, R i)^2 / 2 - 3*δ*dist₁ τ P R ^ 2 ≤ H P - H R

def Invariant (H : (Fin 4 → B) → ℝ) : Prop :=
  ∀ P, Projections P → ∀ u : unitary B, H (rotate u P) = H P

lemma absorb_real {d e t a b δ h : ℝ}
    (hd : d ≤ (a*e + b*δ*t)^2)
    (hscore : e^2 / 2 - 3*δ*t^2 ≤ h)
    (hsmall : 12*a^2*δ + 2*b^2*δ^2 ≤ 1/8) :
    d ≤ 4*a^2*h + t^2/8 := by
  linarith only [hd,sq_nonneg (a*e - b*δ*t),mul_le_mul_of_nonneg_left hscore (sq_nonneg a),
    mul_le_mul_of_nonneg_right hsmall (sq_nonneg t)]

theorem global_lower_bound [Nontrivial B] (hτ : Repairable τ)
    {R A : Fin 4 → B} (hr : Projections R) (ha : Projections A)
    {z C δ : ℝ} (hz : (∑ i, A i) = z • (1:B))
    (hC : 0 < C) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hsmall : 12*(2*C)^2*δ + 2*(101+100*C)^2*δ^2 ≤ 1/8)
    (hfix : FixedBound τ A z C) (hmove : SmallMotion τ A R δ)
    {H : (Fin 4 → B) → ℝ} (hinv : Invariant H) (hscore : Dominates τ H R δ) :
    Coercive τ H R (1/(8*(2*C)^2)) := by
  intro P hp
  have h₁ (u : unitary B) :
      2 * (orbitSq τ P R - 4*(2*C)^2*(H P - H R)) ≤ distSq τ P (rotate u R) := by
    let Q := rotate (star u) P
    have hq : Projections Q := rotate_proj _ hp
    obtain ⟨w,hw⟩ := move_orbit τ hτ hq hr ha hz hC.le hδ hδ' hfix hmove
    have hh := (orbit_rotate_le τ hτ.cyclic P R u w).trans
      ((dist₁_bounds τ Q (rotate w R)).1.trans (pow_le_pow_left₀
        (dist₁_nonneg τ Q (rotate w R)) hw 2))
    have hs := absorb_real hh (hscore Q hq) hsmall
    have hu : H Q = H P := hinv P hp _
    have hd : distSq τ Q R = distSq τ P (rotate u R) := distSq_rotate τ hτ.cyclic P R u
    rw [hu] at hs
    linarith only [hs,hd,(dist₁_bounds τ Q R).2]
  have hh : 2*(orbitSq τ P R - 4*(2*C)^2*(H P-H R)) ≤ orbitSq τ P R := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨u,rfl⟩
    exact h₁ u
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  linarith only [hh]

theorem radius (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ r →
      δ ≤ 1 ∧ 12*(2*C)^2*δ + 2*(101+100*C)^2*δ^2 ≤ 1/8 := by
  let D := 1+12*(2*C)^2+2*(101+100*C)^2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨(1/8)/D,by positivity,?_⟩
  intro δ hδ h
  have hh := (le_div_iff₀ hD).mp h
  have h1 : δ ≤ 1 := by
    have hD' : 1 ≤ D := by unfold D; nlinarith [sq_nonneg (101+100*C)]
    linarith only [hh,mul_le_mul_of_nonneg_left hD' hδ]
  refine ⟨h1,?_⟩
  unfold D at hh
  have hs : δ^2 ≤ δ := by rw [_root_.sq]; exact mul_le_of_le_one_right hδ h1
  linarith only [hδ,hh,mul_le_mul_of_nonneg_left hs (sq_nonneg (101+100*C))]

end SynchronousBinary.Tsirelson.GlobalCritical
