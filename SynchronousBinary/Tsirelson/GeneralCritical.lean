import SynchronousBinary.Tsirelson.GeneralStability
import SynchronousBinary.Tsirelson.GeneralCauchyOperator
import SynchronousBinary.Tsirelson.GlobalCriticalBranch

/-! Lemma 12.2 for general analytic perturbations on any fixed complex
neighborhood of [0,4]. The critical tuple is analytic as a function of
the coefficients and of the perturbing function in the supremum norm.
The coercivity constant and the neighborhood for uniqueness are uniform
over all admissible perturbations and matrix multiplicities. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.GlobalCritical
open Filter Topology SmoothTrace
open scoped Matrix.Norms.Frobenius BoundedContinuousFunction ComplexOrder

namespace General

abbrev Parameters (Ω : Set ℂ) := (Fin 4 → ℝ) × Band.Edges × (Ω →ᵇ ℂ)

def coefficients {Ω : Set ℂ} (T : (Ω →ᵇ ℂ) →L[ℝ] Coeff) : Parameters Ω →L[ℝ] Input :=
  let snd := ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Band.Edges × (Ω →ᵇ ℂ))
  ((ContinuousLinearMap.fst ℝ Band.Edges (Ω →ᵇ ℂ)).comp snd).prod
    (T.comp ((ContinuousLinearMap.snd ℝ Band.Edges (Ω →ᵇ ℂ)).comp snd))

def restrict {Ω : Set ℂ} (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f Ω)
    {σ : ℝ} (hb : ∀ u ∈ Ω, ‖f u‖ ≤ σ) : Ω →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun u : Ω => f u)
    (continuousOn_iff_continuous_domRestrict.mp hf.continuousOn) σ (fun u => hb u u.property)

def scoreData (n : ℕ) (b : Fin 4 → ℝ) (C : Band.Edges) (f : ℂ → ℂ) : Data where
  z := level n
  b := b
  c := C
  f := fun t => (f t).re
  g := fun t => (deriv f t).re

end General

open General

/-- Uniform analytic critical points and global quadratic growth.
`Minimum.stable` specializes via `Stable.matrix` and `Stable.diffuse`;
`Minimum.unique` is uniqueness up to simultaneous unitary conjugation. -/
theorem lemma_12_2 (n : ℕ) (Ω : Set ℂ) (ho : IsOpen Ω)
    (hΩ : ∀ t ∈ Interval, (t:ℂ) ∈ Ω) :
    ∃ (R : Parameters Ω → Fin 4 → Rigid.Mat n) (ε c ρ K : ℝ),
      0 < ε ∧ 0 < c ∧ 0 < ρ ∧ 0 ≤ K ∧
      (∀ i, R 0 i = physical (Band.sPhys n i)) ∧
      ∀ (σ : ℝ), 0 ≤ σ → σ ≤ ε → ∀ (b : Fin 4 → ℝ) (C : Band.Edges),
        (∀ i j, C i j = C j i) → (∀ i, |b i| ≤ σ) → (∀ i j, |C i j| ≤ σ) →
        ∀ (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f Ω),
          (∀ t ∈ Interval, (f t).im = 0) → ∀ hb : ∀ u ∈ Ω, ‖f u‖ ≤ σ,
          let p : Parameters Ω := (b,C,General.restrict f hf hb)
          (∀ i, AnalyticAt ℝ (fun q => R q i) p) ∧
          (∀ i, ‖R p i - physical (Band.sPhys n i)‖ ≤ K*σ) ∧
          Minimum n (scoreData n b C f) (R p) c ρ := by
  obtain ⟨r,M,T,hr,hM,_,hTaylor⟩ := cauchy_operator Ω ho hΩ (level n) (anchor_interval n)
  obtain ⟨R,ε,c,ρ,K,hε,hc,hρ,hK,h0,H⟩ := coefficient_solution n hr
  have hm : 0 < 1 + M := by positivity
  refine ⟨fun q => R (coefficients T q), ε/(1+M), c, ρ, K*(1+M), by positivity,
    hc,hρ,by positivity,?_,?_⟩
  · intro i
    change R (coefficients T 0) i = _
    rw [map_zero,h0]
  intro σ hσ hsmall b C hs hB hC f hf hreal hb p
  have hmσ : (1+M)*σ ≤ ε := (mul_comm _ _).trans_le ((le_div_iff₀ hm).mp hsmall)
  have hσ' : σ ≤ (1+M)*σ := by nlinarith
  have hM' : M*σ ≤ (1+M)*σ := by linarith
  obtain ⟨hF,hG,hg,ht,ha⟩ := hTaylor f σ hσ hf hreal hb
  obtain ⟨ha',hsum⟩ := ha (General.restrict f hf hb) (fun _ => rfl)
  have hC' : ‖C‖ ≤ σ := by
    apply (pi_norm_le_iff_of_nonneg hσ).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hσ).mpr
    intro j
    exact hC i j
  have hp : ‖coefficients T p‖ ≤ (1+M)*σ :=
    max_le (hC'.trans hσ') (ha'.trans hM')
  obtain ⟨hAnal,hdisp,hmin⟩ := H (coefficients T p) (hp.trans hmσ)
  refine ⟨fun i => AnalyticAt.comp (f := coefficients T) (g := fun q => R q i)
    (hAnal i) ((coefficients T).analyticAt p),fun i => ?_,?_⟩
  · rw [mul_assoc]
    exact (hdisp i).trans (mul_le_mul_of_nonneg_left hp hK)
  · have hreg : (scoreData n b C f).Regular ε :=
      ⟨hs,fun i j => (hC i j).trans (hσ'.trans hmσ),hF,hG,fun s hs t ht' =>
        (ht s hs t ht').trans (mul_le_mul_of_nonneg_right (hM'.trans hmσ) (sq_nonneg _))⟩
    exact hmin _ rfl hreg (fun i => (hB i).trans (hσ'.trans hmσ))
      (fun t h => (hg t h).trans (hM'.trans hmσ)) rfl hsum

end SynchronousBinary.Tsirelson.GlobalCritical
