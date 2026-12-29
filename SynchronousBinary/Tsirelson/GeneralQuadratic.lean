import SynchronousBinary.Tsirelson.GeneralCritical

/-! Arbitrary arrays of quadratic coefficients may be symmetrized,
because the score is tracial. The dependence on the original array
remains analytic. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.GlobalCritical
open SmoothTrace
open scoped Matrix.Norms.Frobenius BoundedContinuousFunction ComplexOrder CStarAlgebra

namespace General

def symmetrize : Band.Edges →L[ℝ] Band.Edges :=
  LinearMap.toContinuousLinearMap {
    toFun C := fun i j => (C i j + C j i) / 2
    map_add' C D := by ext i j; simp only [Pi.add_apply]; ring
    map_smul' a C := by ext i j; simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]; ring
  }

lemma symmetrize_apply (C : Band.Edges) (i j : Fin 4) :
    symmetrize C i j = (C i j + C j i) / 2 := rfl

lemma symmetrize_energy {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (τ : B →ₚ[ℂ] ℂ) (ht : ∀ x y, τ (x * y) = τ (y * x)) (n : ℕ)
    (b : Fin 4 → ℝ) (C : Band.Edges) (f : ℂ → ℂ) :
    (scoreData n b (symmetrize C) f).energy τ = (scoreData n b C f).energy τ := by
  funext P
  have h : (∑ i, ∑ j, C j i * (τ (P i * P j)).re) =
      ∑ i, ∑ j, C i j * (τ (P i * P j)).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ht]
  simp only [Data.energy,Data.residual,Data.quad,scoreData,symmetrize_apply,
    div_mul_eq_mul_div,add_mul,← Finset.sum_div,Finset.sum_add_distrib,h]
  ring


def canonical {Ω : Set ℂ} : Parameters Ω →L[ℝ] Parameters Ω :=
  let snd := ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Band.Edges × (Ω →ᵇ ℂ))
  let C := (ContinuousLinearMap.fst ℝ Band.Edges (Ω →ᵇ ℂ)).comp snd
  let f := (ContinuousLinearMap.snd ℝ Band.Edges (Ω →ᵇ ℂ)).comp snd
  (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Band.Edges × (Ω →ᵇ ℂ))).prod
    ((symmetrize.comp C).prod f)

end General

open General

theorem lemma_12_2_arbitrary (n : ℕ) (Ω : Set ℂ) (ho : IsOpen Ω)
    (hΩ : ∀ t ∈ Interval, (t:ℂ) ∈ Ω) :
    ∃ (R : Parameters Ω → Fin 4 → Rigid.Mat n) (ε c ρ K : ℝ),
      0 < ε ∧ 0 < c ∧ 0 < ρ ∧ 0 ≤ K ∧
      (∀ i, R 0 i = physical (Band.sPhys n i)) ∧
      ∀ (σ : ℝ), 0 ≤ σ → σ ≤ ε → ∀ (b : Fin 4 → ℝ) (C : Band.Edges),
        (∀ i, |b i| ≤ σ) → (∀ i j, |C i j| ≤ σ) →
        ∀ (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f Ω),
          (∀ t ∈ Interval, (f t).im = 0) → ∀ hb : ∀ u ∈ Ω, ‖f u‖ ≤ σ,
          let p : Parameters Ω := (b,C,General.restrict f hf hb)
          (∀ i, AnalyticAt ℝ (fun q => R q i) p) ∧
          (∀ i, ‖R p i - physical (Band.sPhys n i)‖ ≤ K*σ) ∧
          Minimum n (scoreData n b (symmetrize C) f) (R p) c ρ ∧
          Stable n (scoreData n b C f) (R p) c := by
  obtain ⟨R,ε,c,ρ,K,hε,hc,hρ,hK,h0,H⟩ := lemma_12_2 n Ω ho hΩ
  refine ⟨fun q => R (canonical q),ε,c,ρ,K,hε,hc,hρ,hK,?_,?_⟩
  · intro i
    change R (canonical (0 : Parameters Ω)) i = _
    rw [map_zero,h0]
  intro σ hσ he b C hB hC f hf hr hb p
  have hs : ∀ i j, symmetrize C i j = symmetrize C j i := by
    intro i j
    rw [symmetrize_apply,symmetrize_apply,add_comm]
  have hc' : ∀ i j, |symmetrize C i j| ≤ σ := by
    intro i j
    rw [symmetrize_apply,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_add_le (C i j) (C j i),hC i j,hC j i]

  obtain ⟨ha,hd,hm⟩ := H σ hσ he b _ hs hB hc' f hf hr hb
  refine ⟨fun i => AnalyticAt.comp (f := canonical) (g := fun q => R q i)
    (ha i) (canonical.analyticAt p),hd,hm,?_⟩
  intro B _ _ _ _ τ ht F hF
  rw [← symmetrize_energy τ ht.cyclic]
  exact hm.stable _ τ ht F hF

end SynchronousBinary.Tsirelson.GlobalCritical
