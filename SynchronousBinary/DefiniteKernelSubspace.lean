import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic

noncomputable section
namespace SynchronousBinary

theorem definite_kernel_subspace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : LinearMap.BilinForm ℝ E) (s : ℝ) (k m : ℕ)
    (f : E →ₗ[ℝ] (Fin k → ℝ)) (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (hdim : m+k≤Module.finrank ℝ V)
    (hpos : ∀ x∈V, x≠0 → 0<s*B x x) :
    ∃ W : Submodule ℝ E, W≤V ∧ W≤LinearMap.ker f ∧ m≤Module.finrank ℝ W ∧
      (∀ x∈W, x≠0 → 0<s*B x x) := by
  let g := f.comp V.subtype
  let W := (LinearMap.ker g).map V.subtype
  have hWV : W≤V := by
    rintro x ⟨v, _, rfl⟩
    exact v.property
  refine ⟨W, hWV, ?_, ?_, fun x hx => hpos x (hWV hx)⟩
  · rintro x ⟨v, hv, rfl⟩
    exact hv
  · have hrank := g.finrank_range_add_finrank_ker
    have hrange : Module.finrank ℝ (LinearMap.range g)≤k := by
      simpa using (LinearMap.range g).finrank_le
    have hW : Module.finrank ℝ W=Module.finrank ℝ (LinearMap.ker g) :=
      Submodule.finrank_map_subtype_eq V (LinearMap.ker g)
    omega

end SynchronousBinary
