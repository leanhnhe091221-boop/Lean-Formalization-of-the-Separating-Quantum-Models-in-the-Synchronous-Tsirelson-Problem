import SynchronousBinary.Shared.Projections.DiagonalSpectralDefinitions
import SynchronousBinary.Shared.Analysis.RepresentedAmplifiedTrace
import SynchronousBinary.Eight.Clocks.ClockPartitionCoordinateTrace
import SynchronousBinary.Shared.Projections.FiniteSpectralResolution
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! Coordinate projections give the actual diagonal spectral resolution and
the amplified block-square trace equals the trace of a single matrix entry. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.MatrixSpectral
open Matrix
open scoped ComplexOrder BigOperators
variable {I A B : Type*} [Fintype I] [DecidableEq I]
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

lemma coordinate_isStarProjection (i : I) : IsStarProjection (Matrix.single i i (1:A)) := by
  constructor
  · change Matrix.single i i (1:A)*Matrix.single i i 1=Matrix.single i i 1
    simp
  · change (Matrix.single i i (1:A))ᴴ=Matrix.single i i 1
    simp

lemma scalarDiagonal_hermitian (ν : I → ℝ) : (scalarDiagonal ν).IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  change star (fun i => (ν i:ℂ))=fun i => (ν i:ℂ)
  funext i
  simp

lemma scalarDiagonal_isUnit (ν : I → ℝ) (hν : ∀ i, ν i≠0) : IsUnit (scalarDiagonal ν) := by
  apply Matrix.isUnit_diagonal.mpr
  exact Pi.isUnit_iff.mpr (fun i => isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hν i)))

lemma scalarDiagonal_embedding (ν : I → ℝ) :
    scalarEmbedding (A := A) (scalarDiagonal ν)=Matrix.diagonal (fun i => ν i • (1:A)) := by
  ext i j
  by_cases hij : i=j
  · subst j
    simp [scalarEmbedding_apply,scalarDiagonal,Complex.coe_smul]
  · simp [scalarEmbedding_apply,scalarDiagonal,Matrix.diagonal_apply_ne _ hij,hij]

lemma positiveDiagonal_embedding (ν : I → ℝ) :
    scalarEmbedding (A := A) (positiveDiagonal ν)=Matrix.diagonal (fun i => if 0<ν i then (1:A) else 0) := by
  ext i j
  by_cases hij : i=j
  · subst j
    by_cases hi : 0<ν i <;> simp [scalarEmbedding_apply,positiveDiagonal,hi]
  · simp [scalarEmbedding_apply,positiveDiagonal,Matrix.diagonal_apply_ne _ hij,hij]

theorem coordinate_spectral_resolution (Φ : Matrix I I A ≃⋆ₐ[ℂ] B) (ν : I → ℝ) :
    let e := fun i : I => Φ (Matrix.single i i 1)
    (∀ i, IsStarProjection (e i)) ∧ (∀ i j, i≠j → e i*e j=0) ∧
      (∑ i, e i)=1 ∧
      FiniteSpectral.operator e ν=Φ (scalarEmbedding (scalarDiagonal ν)) ∧
      FiniteSpectral.positiveProjection e ν=Φ (scalarEmbedding (positiveDiagonal ν)) := by
  classical
  refine ⟨fun i => (coordinate_isStarProjection i).map Φ,?_,?_,?_,?_⟩
  · intro i j hij
    rw [←map_mul]
    simp [hij]
  · rw [←map_sum,Matrix.sum_single_one,map_one]
  · change (∑ i, ν i • Φ (Matrix.single i i 1))=_
    simp only [←Complex.coe_smul,←map_smul,←map_sum]
    simp only [Complex.coe_smul,Matrix.smul_single,Matrix.sum_single_eq_diagonal,
      scalarDiagonal_embedding]
  · change (∑ i with 0<ν i, Φ (Matrix.single i i 1))=_
    rw [←map_sum,positiveDiagonal_embedding,Finset.sum_filter,←Matrix.sum_single_eq_diagonal]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0<ν i <;> simp [hi]

lemma diagonal_quadratic (Φ : Matrix I I A ≃⋆ₐ[ℂ] B) (ρ : A →ₚ[ℂ] ℂ)
    (ν : I → ℝ) (U : B) :
    FiniteSpectral.spectralQuadratic (representedTrace Φ ρ)
      (fun i => Φ (Matrix.single i i 1)) ν U=diagonalQuadratic ρ ν (Φ.symm U) := by
  unfold FiniteSpectral.spectralQuadratic diagonalQuadratic
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [representedTrace_block_square]
  exact congrArg (fun z : ℂ => z.re/(ν i-ν j))
    (ClockPartition.coordinate_block_trace ρ (Φ.symm U) i j)

end SynchronousBinary.MatrixSpectral
