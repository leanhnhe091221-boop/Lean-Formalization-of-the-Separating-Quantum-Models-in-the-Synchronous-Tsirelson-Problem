import SynchronousBinary.Shared.Analysis.GrowingMatrixApproximation
import SynchronousBinary.Matrix.Projections.MatrixProjectionUltralimit
import SynchronousBinary.Matrix.Ultraproducts.MatrixUltraproductDiffuse
import SynchronousBinary.Matrix.Ultraproducts.MatrixQuotientMomentApproximation

/-! Every matrix-approximable finite moment table has an exact realization
in a concrete diffuse factor with faithful normal trace. Its full finite
projection moment theory is still matrix approximable. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Filter
open scoped ComplexOrder
variable {ι : Type*}

theorem matrixApproximable_diffuse_factor_realization (m : Moments ι) (hm : MatrixApproximable m) :
    ∃ (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
      (M : VonNeumannAlgebra (MatrixTraceHilbert dims hd (hyperfilter ℕ)))
      (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (F : MatrixTracialQuotient dims (hyperfilter ℕ : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra)
      (Q : ι → M.toStarSubalgebra),
      VonNeumannFactor.IsFactor M ∧ VonNeumannProjection.Diffuse M ∧ τ 1=1 ∧
      (∀ a b, τ (a*b)=τ (b*a)) ∧ (∀ a, τ (star a*a)=0 → a=0) ∧
      VonNeumannProjection.NormalOnPositive M τ ∧
      (∀ x, τ (F x)=matrixUltratrace dims hd (hyperfilter ℕ) x) ∧
      (∀ i, IsStarProjection (Q i)) ∧ ∀ i j, (τ (Q i*Q j)).re=m i j := by
  obtain ⟨dims,hd,hgrow,P,hP,ht⟩ := matrixApproximable_growing_sequence m hm
  obtain ⟨M,τ,F,Q,h1,htr,hfaith,hnormal,hF,hQ,hmatch⟩ :=
    projection_sequence_normal_realization dims hd (hyperfilter ℕ) Nat.hyperfilter_le_atTop P hP m
      (fun i j => (ht i j).mono_left Nat.hyperfilter_le_atTop)
  exact ⟨dims,hd,M,τ,F,Q,matrixQuotient_equiv_isFactor dims hd (hyperfilter ℕ) M F,
    matrixQuotient_equiv_diffuse dims hd (hyperfilter ℕ) (hgrow.mono_left Nat.hyperfilter_le_atTop)
      M τ F hfaith hF,h1,htr,hfaith,hnormal,hF,hQ,hmatch⟩

theorem matrixQuotient_equiv_all_projection_moments {κ H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (dims : κ → ℕ) (hd : ∀ i, 0 < dims i) (U : Ultrafilter κ)
    (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (F : MatrixTracialQuotient dims (U : Filter κ) ≃⋆ₐ[ℂ] M.toStarSubalgebra)
    (hF : ∀ x, τ (F x)=matrixUltratrace dims hd U x)
    [Fintype ι] (Q : ι → M.toStarSubalgebra) (hQ : ∀ i, IsStarProjection (Q i)) :
    MatrixApproximable (fun i j => (τ (Q i*Q j)).re) := by
  have ha := matrixQuotient_projection_moments_approximable dims hd U
    (fun i => F.symm (Q i)) (fun i => (hQ i).map F.symm.toStarAlgHom)
  have he : (fun i j => (matrixUltratrace dims hd U (F.symm (Q i)*F.symm (Q j))).re)=
      (fun i j => (τ (Q i*Q j)).re) := by
    funext i j
    rw [← hF,map_mul F,F.apply_symm_apply,F.apply_symm_apply]
  rwa [he] at ha

end SynchronousBinary.MatrixAnalysis
