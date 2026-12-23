import SynchronousBinary.Matrix.Projections.MatrixProjectionUltralimit
import SynchronousBinary.Matrix.Ultraproducts.MatrixQuotientMomentApproximation

/-! Finite matrix moment closure is exactly projection realization in some
actual matrix tracial ultraproduct. The concrete model has a faithful normal
trace and is star-isomorphic to the 2-norm quotient. This does not identify
that model with the specified hyperfinite-factor ultrapower. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Filter
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι]

theorem matrixApproximable_iff_normal_matrix_ultraproduct (m : Moments ι) :
    MatrixApproximable m ↔
      ∃ (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
        (M : VonNeumannAlgebra (MatrixTraceHilbert dims hd (hyperfilter ℕ)))
        (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
        (F : MatrixTracialQuotient dims (hyperfilter ℕ : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra)
        (Q : ι → M.toStarSubalgebra),
        τ 1=1 ∧ (∀ a b, τ (a*b)=τ (b*a)) ∧
        (∀ a, τ (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnPositive M τ ∧
        (∀ x, τ (F x)=matrixUltratrace dims hd (hyperfilter ℕ) x) ∧
        (∀ i, IsStarProjection (Q i)) ∧ ∀ i j, (τ (Q i*Q j)).re=m i j := by
  constructor
  · exact matrixApproximable_normal_ultraproduct_realization m
  · rintro ⟨dims,hd,M,τ,F,Q,_,_,_,_,hF,hQ,hm⟩
    have ha := matrixQuotient_projection_moments_approximable dims hd (hyperfilter ℕ)
      (fun i => F.symm (Q i)) (fun i => (hQ i).map F.symm.toStarAlgHom)
    have he : (fun i j => (matrixUltratrace dims hd (hyperfilter ℕ)
        (F.symm (Q i)*F.symm (Q j))).re)=m := by
      funext i j
      rw [← hF,map_mul,F.apply_symm_apply,F.apply_symm_apply,hm]
    rwa [he] at ha

theorem matrixVonNeumann_projection_moments_approximable (dims : ℕ → ℕ)
    (hd : ∀ n, 0 < dims n) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (Q : ι → (matrixVonNeumannAlgebra dims hd U).toStarSubalgebra)
    (hQ : ∀ i, IsStarProjection (Q i)) :
    MatrixApproximable (fun i j => (matrixFinitePositiveTrace dims hd U (Q i*Q j)).re) := by
  let F := matrixFiniteEquiv dims hd U hU
  have ha := matrixQuotient_projection_moments_approximable dims hd U
    (fun i => F.symm (Q i)) (fun i => (hQ i).map F.symm.toStarAlgHom)
  have he : (fun i j => (matrixUltratrace dims hd U
      (F.symm (Q i)*F.symm (Q j))).re)=
      (fun i j => (matrixFinitePositiveTrace dims hd U (Q i*Q j)).re) := by
    funext i j
    rw [← matrixFiniteEquiv_trace dims hd U hU]
    change (matrixFiniteTrace dims hd U (F (F.symm (Q i)*F.symm (Q j)))).re=_
    rw [map_mul,F.apply_symm_apply,F.apply_symm_apply]
    rfl
  rwa [he] at ha

end SynchronousBinary.MatrixAnalysis
