import SynchronousBinary.Eight.Compression.TraceQuadraticBounds
import SynchronousBinary.Matrix.Spectral.MatrixTraceNormDefinitions
import SynchronousBinary.Shared.Projections.DiagonalSpectralDefinitions
import SynchronousBinary.Shared.Analysis.RepresentedAmplifiedTrace

/-! The spectral quadratic coefficient is Lipschitz in the trace two-norm,
with a constant depending only on the positive-to-negative spectral gap. -/
noncomputable section
namespace SynchronousBinary.MatrixSpectral
open scoped ComplexOrder BigOperators
variable {I A : Type*} [Fintype I] [DecidableEq I]
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [DecidableEq I] in
lemma matrixTraceNorm_projection (ρ : A →ₚ[ℂ] ℂ) (X : Matrix I I A)
    (hX : IsStarProjection X) (ht : (∑ i, ρ (X i i))=1) : matrixTraceNorm ρ X=1 := by
  have he := congrArg Complex.re ((projection_blocks_total ρ.toLinearMap.toAddMonoidHom X hX).trans ht)
  simp only [Complex.re_sum,Complex.one_re,LinearMap.toAddMonoidHom_coe,
    PositiveLinearMap.coe_toLinearMap] at he
  rw [matrixTraceNorm,he,Real.sqrt_one]

lemma matrixTraceNorm_represented {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B]
    (Φ : Matrix I I A ≃⋆ₐ[ℂ] B) (ρ : A →ₚ[ℂ] ℂ) (X : Matrix I I A) :
    matrixTraceNorm ρ X=Real.sqrt ((representedTrace Φ ρ) (star (Φ X)*Φ X)).re := by
  rw [←map_star,←map_mul,representedTrace_map]
  simp only [matrixTraceNorm,Matrix.star_eq_conjTranspose,Matrix.mul_apply,
    Matrix.conjTranspose_apply,map_sum,Complex.re_sum]
  congr 1
  exact Finset.sum_comm

omit [DecidableEq I] in
theorem diagonalQuadratic_lipschitz (ρ : A →ₚ[ℂ] ℂ) (ν : I → ℝ)
    (d : ℝ) (hd : 0<d) (hgap : ∀ i j, 0<ν i → ν j<0 → d≤ν i-ν j)
    (X Y : Matrix I I A) :
    |diagonalQuadratic ρ ν X-diagonalQuadratic ρ ν Y|≤
      (matrixTraceNorm ρ X+matrixTraceNorm ρ Y)/d*matrixTraceNorm ρ (X-Y) := by
  classical
  let w : I × I → ℝ := fun ij => if 0<ν ij.1 ∧ ν ij.2<0 then (ν ij.1-ν ij.2)⁻¹ else 0
  have hw (ij : I × I) : 0≤w ij ∧ w ij≤d⁻¹ := by
    dsimp [w]
    split_ifs with h
    · exact ⟨inv_nonneg.mpr (by linarith [h.1,h.2]),
        (inv_le_inv₀ (by linarith [h.1,h.2]) hd).mpr (hgap _ _ h.1 h.2)⟩
    · exact ⟨le_rfl,inv_nonneg.mpr hd.le⟩
  have he (Z : Matrix I I A) :
      (∑ ij : I × I, w ij*(ρ (star (Z ij.1 ij.2)*Z ij.1 ij.2)).re)=
        diagonalQuadratic ρ ν Z := by
    simp only [Fintype.sum_prod_type,diagonalQuadratic,Finset.sum_filter,w]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0<ν i
    · simp only [hi,true_and,ite_true]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : ν j<0 <;> simp [hj,div_eq_mul_inv,mul_comm]
    · simp [hi]
  have h := TraceQuadratic.weighted_trace_squares_lipschitz ρ w d⁻¹
    (inv_nonneg.mpr hd.le) hw (fun ij => X ij.1 ij.2) (fun ij => Y ij.1 ij.2)
  rw [he X,he Y] at h
  simp only [Fintype.sum_prod_type] at h
  simpa only [matrixTraceNorm,Matrix.sub_apply,div_eq_mul_inv,mul_comm _ d⁻¹] using h

end SynchronousBinary.MatrixSpectral
