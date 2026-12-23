import SynchronousBinary.Six.Geometry.SixHingeSums
import SynchronousBinary.Six.Analysis.SixConvexLaws
import SynchronousBinary.Six.Analysis.SixContinuousLaws
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-! A single comparison point which dominates every positive-part threshold and
matches the first moment dominates *all* continuous convex spectral tests. -/
noncomputable section
namespace SynchronousBinary.Six
open Set
open scoped CStarAlgebra
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

def HingeLawLE (τ : A →ₗ[ℝ] ℝ) (σ : B →ₗ[ℝ] ℝ) (x : A) (y : B) : Prop :=
  ∀ a : ℝ, τ (cfc (fun t : ℝ => max (t-a) 0) x) ≤ σ (cfc (fun t : ℝ => max (t-a) 0) y)

/-- This scalar test really is the positive-part operator used by the extra row. -/
theorem cfc_hinge (x : A) (hx : IsSelfAdjoint x) (a : ℝ) :
    cfc (fun t : ℝ => max (t-a) 0) x = (x - a • 1)⁺ := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc]
  change cfc (fun t : ℝ => (t-a)⁺) x = _
  rw [cfc_comp' (fun t : ℝ => t⁺) (fun t : ℝ => t-a) x, cfc_sub (fun t : ℝ => t) (fun _ => a) x, cfc_id' ℝ x hx, cfc_const a x hx,
    Algebra.algebraMap_eq_smul_one]

private theorem cfc_affine (x : A) (hx : IsSelfAdjoint x) (a b : ℝ) :
    cfc (fun t : ℝ => a+b*t) x = a • 1+b • x := by
  rw [cfc_add (a := x) (fun _ : ℝ => a) (fun t => b*t), cfc_const a x hx, cfc_const_mul_id b x hx,
    Algebra.algebraMap_eq_smul_one]

private theorem cfc_add_hinge (g : ℝ → ℝ) (hg : Continuous g) (a b : ℝ) (x : A) :
    cfc (fun t : ℝ => g t+b*max (t-a) 0) x = cfc g x + b • cfc (fun t : ℝ => max (t-a) 0) x := by
  rw [cfc_add (a := x) g _ hg.continuousOn (by fun_prop), cfc_const_mul b (fun t : ℝ => max (t-a) 0)]

/-- Positive-part tests, matching masses, and matching means imply the convex
order needed on the tangent planes. No finite-dimensional assumption. -/
theorem HingeLawLE.convex {τ : A →ₗ[ℝ] ℝ} {σ : B →ₗ[ℝ] ℝ} {x : A} {y : B}
    (h : HingeLawLE τ σ x y) (h1 : τ 1 = σ 1) (hm : τ x = σ y) (hx : IsSelfAdjoint x)
    (hy : IsSelfAdjoint y) (ct : Continuous τ) (cs : Continuous σ) : ConvexLawLE τ σ x y := by
  have tests {g : ℝ → ℝ} (hg : HingeSum g) : τ (cfc g x) ≤ σ (cfc g y) := by
    induction hg with
    | affine a b => simp only [cfc_affine _ hx, cfc_affine _ hy, map_add, map_smul, h1, hm, le_refl]
    | add hg a c hc ih =>
      rw [cfc_add_hinge _ hg.continuous, cfc_add_hinge _ hg.continuous, map_add, map_add, map_smul, map_smul]
      exact add_le_add ih (mul_le_mul_of_nonneg_left (h a) hc)
  intro f hf hconv
  let r := max (‖x‖*‖(1:A)‖) (‖y‖*‖(1:B)‖)+1
  let S := Icc (-r) r
  have sx : spectrum ℝ x ⊆ S := fun t ht => abs_le.mp ((spectrum.norm_le_norm_mul_of_mem ht).trans
    ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)))
  have sy : spectrum ℝ y ⊆ S := fun t ht => abs_le.mp ((spectrum.norm_le_norm_mul_of_mem ht).trans
    ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)))
  let F := cfcHomSuperset hx sx
  let G := cfcHomSuperset hy sy
  let ok : Set C(S,ℝ) := {g | τ (F g) ≤ σ (G g)}
  have closed : IsClosed ok := isClosed_le (ct.comp (cfcHomSuperset_continuous hx sx))
    (cs.comp (cfcHomSuperset_continuous hy sy))
  let ff := (⟨f, hf⟩ : C(ℝ,ℝ)).restrict S
  have mem : ff ∈ closure ok := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨g, hg, approx⟩ := exists_hinge_approximation hf hconv (-r) r (by linarith) (ε/2) (by positivity)
    let gg := (⟨g, hg.continuous⟩ : C(ℝ,ℝ)).restrict S
    refine ⟨gg, ?_, ?_⟩
    · change τ (F gg) ≤ σ (G gg)
      simpa only [F, G, gg, restrict_calculus] using tests hg
    · apply lt_of_le_of_lt _ (half_lt_self hε)
      apply (ContinuousMap.dist_le (by positivity : (0:ℝ) ≤ ε/2)).mpr
      intro z
      change |f z-g z| ≤ _
      rw [abs_sub_comm]
      exact approx z z.property
  rw [closed.closure_eq] at mem
  change τ (F ff) ≤ σ (G ff) at mem
  simpa only [F, G, ff, restrict_calculus] using mem

end SynchronousBinary.Six
