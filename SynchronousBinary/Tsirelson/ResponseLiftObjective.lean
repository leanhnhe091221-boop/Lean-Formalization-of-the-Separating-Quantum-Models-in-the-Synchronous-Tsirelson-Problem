import SynchronousBinary.Tsirelson.ResponseSpectral
import SynchronousBinary.Tsirelson.ContrastSection

/-! The objective in the projection-sum chart. Moving from projections
to symmetries multiplies the chart coordinate by two. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Response.Phys
open Filter Topology
open scoped Matrix.Norms.Frobenius ComplexOrder
variable {d n : ℕ}

def objective (f : V d → ℝ) (ε : ℝ) (y : V d) : ℝ :=
  (1/2:ℝ) * dual d y y + ε/4 * f ((2:ℝ) • y)

theorem grad_objective (f : V d → ℝ) (ε : ℝ) (y : V d)
    (hf : AnalyticAt ℝ f ((2:ℝ) • y)) :
    grad (objective f ε) y = y + (ε/2) • grad f ((2:ℝ) • y) := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) y
  have hq := (((dual d).toContinuousLinearMap.hasFDerivAt.clm_apply hi).const_mul (1/2:ℝ))
  have hs := (hf.differentiableAt.hasFDerivAt.comp y (hi.const_smul (2:ℝ))).const_mul (ε/4)
  apply (dual d).injective
  rw [grad,ContinuousLinearEquiv.apply_symm_apply,map_add,map_smul,grad,
    ContinuousLinearEquiv.apply_symm_apply]
  unfold objective
  rw [show fderiv ℝ (fun z => (1/2:ℝ) * dual d z z + ε/4 * f ((2:ℝ) • z)) y = _
    from (hq.add hs).fderiv]
  ext v
  change (1/2:ℝ) * (dual d y v + dual d v y) + ε/4 * fderiv ℝ f ((2:ℝ) • y) ((2:ℝ) • v) =
    dual d y v + (ε/2) * fderiv ℝ f ((2:ℝ) • y) v
  rw [dual_swap v y,map_smul,smul_eq_mul]
  ring

theorem hess_objective (f : V d → ℝ) (ε : ℝ) (y : V d)
    (hf : AnalyticAt ℝ f ((2:ℝ) • y)) :
    hess (objective f ε) y = 1 + ε • hess f ((2:ℝ) • y) := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) y
  have hs := ((analytic_grad hf).differentiableAt.hasFDerivAt.comp y
    (hi.const_smul (2:ℝ))).const_smul (ε/2)
  have he : grad (objective f ε) =ᶠ[𝓝 y] fun z => z + (ε/2) • grad f ((2:ℝ) • z) :=
    ((hi.const_smul (2:ℝ)).continuousAt.eventually hf.eventually_analyticAt).mono
      fun z hz => grad_objective f ε z hz
  unfold hess
  rw [he.fderiv_eq]
  refine (hi.add hs).fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro v
  change v + (ε/2) • fderiv ℝ (grad f) ((2:ℝ) • y) ((2:ℝ) • v) =
    v + ε • fderiv ℝ (grad f) ((2:ℝ) • y) v
  rw [map_smul,smul_smul]
  ring_nf

theorem grad_objective_half (f : V d → ℝ) (ε : ℝ) (x : V d)
    (hf : AnalyticAt ℝ f x) (hx : x = -(ε • grad f x)) :
    grad (objective f ε) ((1/2:ℝ) • x) = 0 := by
  have h : (2:ℝ) • ((1/2:ℝ) • x) = x := by module
  rw [grad_objective f ε _ (by rw [h]; exact hf),h]
  conv_lhs => lhs; rw [hx]
  module

theorem hess_objective_half (f : V d → ℝ) (ε : ℝ) (x : V d)
    (hf : AnalyticAt ℝ f x) :
    hess (objective f ε) ((1/2:ℝ) • x) = 1 + ε • hess f x := by
  have h : (2:ℝ) • ((1/2:ℝ) • x) = x := by module
  rw [hess_objective f ε _ (by rw [h]; exact hf),h]

open Band
variable {L : Fin 4 → V (2*n+1) → Mat (2*n+1)}

theorem Section.objective_derivatives (h : Section n L) (c : Edges) :
    ∀ᶠ x in 𝓝 0, ∀ ε : ℝ,
      (x = -(ε • grad (score c L) x) →
        grad (objective (score c L) ε) ((1/2:ℝ) • x) = 0) ∧
      hess (objective (score c L) ε) ((1/2:ℝ) • x) = 1 + ε • hess (score c L) x := by
  filter_upwards [(h.analytic_score c).eventually_analyticAt] with x hx
  exact fun ε => ⟨grad_objective_half _ _ _ hx,hess_objective_half _ _ _ hx⟩

theorem Section.objective_pairing (h : Section n L) (c : Edges)
    {A : Type*} [CStarAlgebra A] [PartialOrder A] (θ : A →ₚ[ℂ] ℂ) :
    ∀ᶠ x in 𝓝 0, ∀ (ε : ℝ) (v w : V (2*n+1)) (a b : A),
      bilinearLift (hess (objective (score c L) ε) ((1/2:ℝ) • x)) θ
        (Lift.tensor v.val a) (Lift.tensor w.val b) =
      ((v.val * w.val).trace + ε * fderiv ℝ (fderiv ℝ (score c L)) x v w) * (θ (a*b)).re := by
  filter_upwards [h.objective_derivatives c] with x hx ε v w a b
  rw [(hx ε).2,bilinear_perturbed θ]

end SynchronousBinary.Tsirelson.Response.Phys
