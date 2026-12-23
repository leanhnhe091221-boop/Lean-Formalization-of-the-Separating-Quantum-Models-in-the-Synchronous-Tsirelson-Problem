import SynchronousBinary.Matrix.Ultraproducts.MatrixQuotientScalarCenter
import SynchronousBinary.Matrix.Ultraproducts.MatrixUltraproductVonNeumann
import SynchronousBinary.Definitions.Factor

/-! The matrix tracial quotient has scalar center, so every concrete
von Neumann realization star-isomorphic to it is a factor. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Filter
open scoped ComplexOrder

theorem matrixQuotient_equiv_isFactor {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (dims : ι → ℕ) (hd : ∀ i, 0 < dims i) (U : Ultrafilter ι)
    (M : VonNeumannAlgebra H)
    (F : MatrixTracialQuotient dims (U : Filter ι) ≃⋆ₐ[ℂ] M.toStarSubalgebra) :
    VonNeumannFactor.IsFactor M := by
  intro z hz
  have hc : ∀ y, Commute (F.symm z) y := by
    intro y
    apply F.injective
    change F (F.symm z*y)=F (y*F.symm z)
    rw [map_mul F,map_mul F,F.apply_symm_apply]
    exact (hz (F y)).eq
  refine ⟨matrixUltratrace dims hd U (F.symm z),?_⟩
  have he := congrArg F (matrixQuotient_center_scalar dims hd U (F.symm z) hc)
  simpa only [F.apply_symm_apply,map_smul,map_one] using he

theorem matrixVonNeumann_isFactor (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    VonNeumannFactor.IsFactor (matrixVonNeumannAlgebra dims hd U) :=
  matrixQuotient_equiv_isFactor dims hd U _ (matrixFiniteEquiv dims hd U hU)

theorem exists_normal_matrix_ultraproduct_factor (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ (M : VonNeumannAlgebra (MatrixTraceHilbert dims hd U))
      (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (F : MatrixTracialQuotient dims (U : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra),
      VonNeumannFactor.IsFactor M ∧ τ 1=1 ∧ (∀ a b, τ (a*b)=τ (b*a)) ∧
      (∀ a, τ (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnPositive M τ ∧
      ∀ x, τ (F x)=matrixUltratrace dims hd U x := by
  obtain ⟨M,τ,F,h1,htr,hfaith,hnormal,hF⟩ := exists_normal_matrix_ultraproduct dims hd U hU
  exact ⟨M,τ,F,matrixQuotient_equiv_isFactor dims hd U M F,h1,htr,hfaith,hnormal,hF⟩

end SynchronousBinary.MatrixAnalysis
