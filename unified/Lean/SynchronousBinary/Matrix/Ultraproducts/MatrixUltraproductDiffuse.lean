import SynchronousBinary.Matrix.Ultraproducts.MatrixQuotientHalfTrace
import SynchronousBinary.Matrix.Ultraproducts.MatrixUltraproductFactor
import SynchronousBinary.Shared.Traces.VonNeumannCStarOrder

/-! Growing matrix dimensions give a diffuse factor, by actual half-trace
subprojections rather than an assumed projection interpolation property. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Filter
open scoped Topology ComplexOrder

theorem matrixQuotient_equiv_diffuse {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (dims : ι → ℕ) (hd : ∀ i, 0 < dims i) (U : Ultrafilter ι)
    (hgrow : Tendsto dims (U : Filter ι) atTop)
    (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (F : MatrixTracialQuotient dims (U : Filter ι) ≃⋆ₐ[ℂ] M.toStarSubalgebra)
    (hfaith : ∀ a, τ (star a*a)=0 → a=0)
    (hF : ∀ x, τ (F x)=matrixUltratrace dims hd U x) :
    VonNeumannProjection.Diffuse M := by
  intro P hP hne
  obtain ⟨y,hy,hyP,hhalf⟩ := matrixQuotient_projection_half_trace dims hd U hgrow
    (F.symm P) (hP.map F.symm.toStarAlgHom)
  have hQ : IsStarProjection (F y) := hy.map F.toStarAlgHom
  have htrace : (τ (F y)).re=(τ P).re/2 := by
    rw [hF,← F.apply_symm_apply P,hF]
    exact hhalf
  have hrne : (τ P).re≠0 := by
    intro hz
    have hpos : 0≤τ P := τ.map_nonneg hP.nonneg
    have hc : τ P=0 := Complex.ext hz (Complex.nonneg_iff.mp hpos).2.symm
    apply hne
    apply hfaith P
    simpa only [hP.isSelfAdjoint.star_eq,hP.isIdempotentElem.eq] using hc
  refine ⟨F y,hQ,(hQ.le_iff_mul_eq_left hP).mpr ?_,?_,?_⟩
  · have he := congrArg F hyP
    simpa only [map_mul,F.apply_symm_apply] using he
  · intro he
    rw [he,map_zero,Complex.zero_re] at htrace
    exact hrne (by linarith)
  · intro he
    rw [he] at htrace
    exact hrne (by linarith)

theorem exists_diffuse_matrix_ultraproduct_factor (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hgrow : Tendsto dims (U : Filter ℕ) atTop) :
    ∃ (M : VonNeumannAlgebra (MatrixTraceHilbert dims hd U))
      (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (F : MatrixTracialQuotient dims (U : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra),
      VonNeumannFactor.IsFactor M ∧ VonNeumannProjection.Diffuse M ∧ τ 1=1 ∧
      (∀ a b, τ (a*b)=τ (b*a)) ∧ (∀ a, τ (star a*a)=0 → a=0) ∧
      VonNeumannProjection.NormalOnPositive M τ ∧
      ∀ x, τ (F x)=matrixUltratrace dims hd U x := by
  obtain ⟨M,τ,F,hfactor,h1,htr,hfaith,hnormal,hF⟩ :=
    exists_normal_matrix_ultraproduct_factor dims hd U hU
  exact ⟨M,τ,F,hfactor,matrixQuotient_equiv_diffuse dims hd U hgrow M τ F hfaith hF,
    h1,htr,hfaith,hnormal,hF⟩

end SynchronousBinary.MatrixAnalysis
