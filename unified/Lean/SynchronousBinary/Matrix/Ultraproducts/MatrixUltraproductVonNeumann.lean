import SynchronousBinary.Matrix.Ultraproducts.MatrixQuotientWOTIdentification
import SynchronousBinary.Shared.Analysis.BicommutantWeakClosure
import SynchronousBinary.Shared.Traces.VonNeumannPositiveNormality

/-! The matrix 2-norm quotient is a concrete von Neumann algebra with its
faithful normalized normal trace. No factor or diffuseness assumption is made. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Filter
open scoped Topology ComplexOrder

variable {ι : Type*} (dims : ι → ℕ) (hd : ∀ i, 0 < dims i) (U : Ultrafilter ι)

theorem matrixOperatorAlgebra_wotClosed :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' (matrixOperatorAlgebra dims hd U :
      Set (MatrixTraceHilbert dims hd U →L[ℂ] MatrixTraceHilbert dims hd U))) := by
  have he : ContinuousLinearMapWOT.ofCLM '' (matrixOperatorAlgebra dims hd U :
      Set (MatrixTraceHilbert dims hd U →L[ℂ] MatrixTraceHilbert dims hd U))=
      (matrixWOTAlgebra dims hd U : Set _) := by
    ext T
    constructor
    · rintro ⟨S,hS,rfl⟩
      exact hS
    · intro hT
      exact ⟨T.toCLM,hT,rfl⟩
  rw [he]
  exact matrixWOTAlgebra_isClosed dims hd U

def matrixVonNeumannAlgebra : VonNeumannAlgebra (MatrixTraceHilbert dims hd U) :=
  Bicommutant.ofWOTClosed (matrixOperatorAlgebra dims hd U)
    (matrixOperatorAlgebra_wotClosed dims hd U)

theorem matrixFiniteTrace_normal_positive :
    VonNeumannProjection.NormalOnPositive (matrixVonNeumannAlgebra dims hd U)
      (matrixFinitePositiveTrace dims hd U) := by
  apply VonNeumannProjection.normal_positive_of_vector _ _ (matrixHilbertEmbedding dims hd U 1)
  intro T
  rfl

theorem exists_normal_matrix_ultraproduct (dims : ℕ → ℕ) (hd : ∀ i, 0 < dims i)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ (M : VonNeumannAlgebra (MatrixTraceHilbert dims hd U))
      (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (F : MatrixTracialQuotient dims (U : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra),
      τ 1=1 ∧ (∀ a b, τ (a*b)=τ (b*a)) ∧
      (∀ a, τ (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnPositive M τ ∧
      ∀ x, τ (F x)=matrixUltratrace dims hd U x := by
  refine ⟨matrixVonNeumannAlgebra dims hd U,matrixFinitePositiveTrace dims hd U,
    matrixFiniteEquiv dims hd U hU,matrixFiniteTrace_one dims hd U,
    matrixFiniteTrace_mul_comm dims hd U,?_,matrixFiniteTrace_normal_positive dims hd U,?_⟩
  · exact fun a => (matrixFiniteTrace_faithful dims hd U a).mp
  · exact matrixFiniteEquiv_trace dims hd U hU

end SynchronousBinary.MatrixAnalysis
