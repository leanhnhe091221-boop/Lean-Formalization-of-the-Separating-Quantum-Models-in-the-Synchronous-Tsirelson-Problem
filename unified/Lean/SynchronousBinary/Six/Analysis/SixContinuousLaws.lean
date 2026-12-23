import SynchronousBinary.Six.Pencils.SixPencilPolynomial
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Tactic

/-! Continuous functional calculus version of equality of moments. The linear
functionals need only be continuous, so the lemma applies to signed or marked
traces as well as states. Both calculi use the *same* compact interval. -/
noncomputable section
namespace SynchronousBinary.Six
open Set Polynomial
open scoped Polynomial
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

theorem restrict_calculus {x : A} (hx : IsSelfAdjoint x) {S : Set ℝ}
    (hs : spectrum ℝ x ⊆ S) (f : ℝ → ℝ) (hf : Continuous f) :
    cfcHomSuperset hx hs ((⟨f, hf⟩ : C(ℝ,ℝ)).restrict S) = cfc f x := by
  rw [cfc_apply f x hx hf.continuousOn]
  rfl

/-- The compactly supported laws agree against every continuous real test. -/
theorem SameMoments.continuous_tests {τ : A →ₗ[ℝ] ℝ} {σ : B →ₗ[ℝ] ℝ} {x : A} {y : B}
    (h : SameMoments τ σ x y) (hτ : Continuous τ) (hσ : Continuous σ)
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) (f : ℝ → ℝ) (hf : Continuous f) :
    τ (cfc f x) = σ (cfc f y) := by
  let r := max (‖x‖ * ‖(1:A)‖) (‖y‖ * ‖(1:B)‖)
  let S := Icc (-r) r
  have sx : spectrum ℝ x ⊆ S := fun t ht => abs_le.mp ((spectrum.norm_le_norm_mul_of_mem ht).trans (le_max_left ..))
  have sy : spectrum ℝ y ⊆ S := fun t ht => abs_le.mp ((spectrum.norm_le_norm_mul_of_mem ht).trans (le_max_right ..))
  let F := cfcHomSuperset hx sx
  let G := cfcHomSuperset hy sy
  have hclosed : IsClosed {g : C(S,ℝ) | τ (F g) = σ (G g)} :=
    isClosed_eq (hτ.comp (cfcHomSuperset_continuous hx sx)) (hσ.comp (cfcHomSuperset_continuous hy sy))
  have H : ∀ g : C(S,ℝ), τ (F g) = σ (G g) := by
    intro g
    apply closure_minimal (s := (polynomialFunctions S : Set C(S,ℝ))) _ hclosed
      (continuousMap_mem_polynomialFunctions_closure (-r) r g)
    rw [polynomialFunctions_coe]
    rintro _ ⟨p, rfl⟩
    change τ (F ((⟨p.eval, p.continuous⟩ : C(ℝ,ℝ)).restrict S)) =
      σ (G ((⟨p.eval, p.continuous⟩ : C(ℝ,ℝ)).restrict S))
    rw [restrict_calculus hx sx, restrict_calculus hy sy, cfc_polynomial p x hx, cfc_polynomial p y hy]
    exact h.polynomial p
  simpa only [F, G, restrict_calculus hx sx f hf, restrict_calculus hy sy f hf] using
    H ((⟨f, hf⟩ : C(ℝ,ℝ)).restrict S)

end SynchronousBinary.Six
