import SynchronousBinary.Tsirelson.ContrastEigen
import SynchronousBinary.Tsirelson.ResponseTangent
import SynchronousBinary.Tsirelson.ResponseContinuity
import SynchronousBinary.Tsirelson.ResponseLiftPair

/-! Physical trial directions for the limiting linearized problem. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Matrix Band Filter Topology
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {d n : ℕ}

def velocity (L : Fin 4 → V d → Mat d) (x : V d) (H : V d →L[ℝ] V d) (g : Fin d → V d)
    (k : Fin d) (i : Fin 4) : Mat d :=
  fderiv ℝ (L i) x (riesz H g k)

private theorem projection_idempotent {S : Mat d} (h : S * S = 1) :
    ((1/2:ℝ) • (1 + S)) * ((1/2:ℝ) • (1 + S)) = (1/2:ℝ) • (1 + S) := by
  simp only [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one,h]
  module

private theorem projection_tangent {S W : Mat d} (h : S * W + W * S = 0) :
    ((1/2:ℝ) • (1 + S)) * W + W * ((1/2:ℝ) • (1 + S)) = W := by
  simp only [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one,
    eq_neg_of_add_eq_zero_left h]
  module

variable {L : Fin 4 → V (2*n+1) → Mat (2*n+1)}

theorem Section.velocity_spec (h : Section n L) :
    ∀ᶠ x in 𝓝 0, ∀ (H : V (2*n+1) →L[ℝ] V (2*n+1)) (g : Fin (2*n+1) → V (2*n+1)),
      let r := projection L x
      let w := velocity L x H g
      (∀ i, r i * r i = r i) ∧ (∀ i, (r i)ᵀ = r i) ∧
      (∀ k i, (w k i)ᵀ = w k i) ∧
      (∀ k i, r i * w k i + w k i * r i = w k i) ∧
      (∀ k, ∑ i, w k i = (riesz H g k).val) := by
  have hd : ∀ᶠ x in 𝓝 0, ∀ i, AnalyticAt ℝ (L i) x :=
    eventually_all.mpr fun i => (h.ha i).eventually_analyticAt
  filter_upwards [h.he,h.he.eventually_nhds,hd] with x he he' ha
  intro H g
  have ht (k) := tangent_derivative L (bPhys n) x (riesz H g k)
    (fun i => (ha i).differentiableAt) he'
  refine ⟨fun i => projection_idempotent (he.1 i).2, ?_, fun k i => ((ht k).1 i).1,
    fun k i => projection_tangent ((ht k).1 i).2, fun k => (ht k).2⟩
  intro i
  simp only [projection,transpose_smul,transpose_add,transpose_one,(he.1 i).1]

/-- For each centered spectral test commuting with the physical sum,
the response solves the full first variation of the critical equation. -/
theorem Section.trial_test (h : Section n L) :
    ∀ᶠ x in 𝓝 0, ∀ c : Edges, (∀ i j, c i j = c j i) →
      x + grad (score c L) x = 0 →
      ∀ H : V (2*n+1) →L[ℝ] V (2*n+1), H = 1 + hess (score c L) x → IsUnit H →
      ∀ g : Fin (2*n+1) → V (2*n+1), (∀ k, Commute (g k).val x.val) →
      ∀ (z : ℝ) (b : Fin 4 → ℝ),
        let R := projection L x
        Lift.Test c R (fun i => (∑ j, R j) - z • 1 + b i • 1 + ∑ j, c i j • R j)
          (velocity L x H g) g := by
  filter_upwards [h.velocity_spec,h.linearized,h.commute_at_anchor] with x hs hl hc'
  intro c hc hx H hH hu g hg z b
  refine ⟨(hs H g).1,?_,(hs H g).2.2.2.1,?_⟩
  · intro i
    simpa only [add_zero] using! hc' c hc 0 (by simp) (Commute.zero_left _) (by simp [hx]) z b i
  · intro k i
    refine hl c hc hx (riesz H g k) (g k) ?_ (hg k) z b i
    have hv := riesz_apply H g hu k
    subst H
    exact hv


/-- Sequential stability of trial directions as both the base point
and the spectral projections move. -/
theorem Section.velocity_tendsto (h : Section n L) :
    ∀ᶠ x in 𝓝 0, ∀ H : V (2*n+1) →L[ℝ] V (2*n+1), IsUnit H →
      ∀ (g : Fin (2*n+1) → V (2*n+1)) (X : ℕ → V (2*n+1))
        (A : ℕ → V (2*n+1) →L[ℝ] V (2*n+1)) (G : ℕ → Fin (2*n+1) → V (2*n+1)),
      Tendsto X atTop (𝓝 x) → Tendsto A atTop (𝓝 H) → Tendsto G atTop (𝓝 g) →
      Tendsto (fun j => velocity L (X j) (A j) (G j)) atTop (𝓝 (velocity L x H g)) := by
  have hd : ∀ᶠ x in 𝓝 0, ∀ i, AnalyticAt ℝ (L i) x :=
    eventually_all.mpr fun i => (h.ha i).eventually_analyticAt
  filter_upwards [hd] with x ha
  intro H hu g X A G hx hA hG
  refine tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun i => ?_
  have hi := (inverse_continuous hu).tendsto.comp hA
  exact tending_apply ((ha i).fderiv.continuousAt.tendsto.comp hx)
    (tending_apply hi (tendsto_pi_nhds.mp hG k))

theorem eigVec_commute (x : V d) (v : Family d) (hv : OrthoRows v) (e : Fin d → ℝ)
    (he : ∀ i, Eig x.val (e i) (v i)) (i : Fin d) : Commute (eigVec v hv i).val x.val := by
  change _ * x.val = x.val * _
  rw [eigVec_val,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    Eig_commute (symm x) (he i)]

end SynchronousBinary.Tsirelson.Response.Phys
