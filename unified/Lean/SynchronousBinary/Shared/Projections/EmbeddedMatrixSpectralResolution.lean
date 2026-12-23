import SynchronousBinary.Matrix.Spectral.MatrixSpectralResolution
import SynchronousBinary.Shared.Projections.FiniteSpectralResolution

/-! A unital complex star algebra representation transports the actual grouped
scalar matrix spectral resolution into the ambient C-star algebra. -/
noncomputable section
namespace SynchronousBinary.MatrixSpectral
open scoped BigOperators
variable {I A : Type*} [Fintype I] [DecidableEq I] [CStarAlgebra A]
variable {H : Matrix I I ℂ}

theorem embedded_resolution (φ : Matrix I I ℂ →⋆ₐ[ℂ] A) (hH : H.IsHermitian) :
    let e : Level hH → A := fun r => φ (projection hH r.val)
    (∀ r, IsStarProjection (e r)) ∧ (∀ r s, r≠s → e r*e s=0) ∧
      (∑ r, e r)=1 ∧ FiniteSpectral.operator e (fun r => r.val)=φ H ∧
      FiniteSpectral.positiveProjection e (fun r => r.val)=φ (positiveProjection hH) := by
  classical
  let e : Level hH → A := fun r => φ (projection hH r.val)
  refine ⟨fun r => (projection_isStarProjection hH r.val).map φ,?_,?_,?_,?_⟩
  · intro r s hrs
    change φ _*φ _=0
    rw [←map_mul,projection_orthogonal hH r.val s.val (fun h => hrs (Subtype.ext h)),map_zero]
  · change (∑ r : Level hH, φ (projection hH r.val))=1
    rw [←map_sum,projection_sum,map_one]
  · change (∑ r : Level hH, r.val • φ (projection hH r.val))=φ H
    simp only [←Complex.coe_smul,←map_smul,←map_sum,spectral_resolution]
  · change (∑ r : Level hH with 0<r.val, φ (projection hH r.val))=φ (positiveProjection hH)
    rw [←map_sum]
    rfl

end SynchronousBinary.MatrixSpectral
