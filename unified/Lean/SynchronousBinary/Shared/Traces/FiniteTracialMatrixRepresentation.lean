import SynchronousBinary.Shared.Correlations.FiniteTraceDensity
import SynchronousBinary.Shared.Correlations.FiniteDensityTensorRealization

/-! Finite-dimensional faithful tracial algebras admit central density matrix models,
with arbitrary trace weights and every algebra element preserved. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [FiniteDimensional ℂ A]

def finiteGNSMatrix (τ : A →ₚ[ℂ] ℂ) :
    A →⋆ₐ[ℂ] Matrix (Fin (Module.finrank ℂ τ.GNS)) (Fin (Module.finrank ℂ τ.GNS)) ℂ where
  toFun a := LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ τ.GNS)
    (τ.gnsStarAlgHom a).toLinearMap
  map_one' := by simp
  map_zero' := by simp
  map_add' := by intros; simp
  map_mul' := by
    intros
    rw [map_mul,ContinuousLinearMap.toLinearMap_mul,map_mul]
  commutes' := by
    intro z
    simp only [Algebra.algebraMap_eq_smul_one,map_smul,map_one,
      ContinuousLinearMap.toLinearMap_smul,ContinuousLinearMap.toLinearMap_one]
  map_star' := by
    intro a
    simp only [map_star]
    change LinearMap.toMatrixOrthonormal _ (τ.gnsStarAlgHom a).adjoint.toLinearMap = _
    rw [← ContinuousLinearMap.adjoint_toLinearMap]
    exact map_star (LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ τ.GNS)) _

lemma finiteGNSMatrix_injective (τ : A →ₚ[ℂ] ℂ)
    (hfaith : ∀ a, τ (star a*a)=0 → a=0) : Function.Injective (finiteGNSMatrix τ) := by
  intro a b h
  apply TracialGNS.left_injective τ hfaith
  apply ContinuousLinearMap.coe_injective
  have hh := (LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ τ.GNS)).injective h
  exact hh

theorem finite_faithful_tracial_matrix_representation (τ : A →ₚ[ℂ] ℂ)
    (hτ : τ 1=1) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0) :
    ∃ (d : ℕ), 0<d ∧ ∃ (π : A →⋆ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
      (ρ : Matrix (Fin d) (Fin d) ℂ),
      Function.Injective π ∧ 0≤ρ ∧ ρ.trace=1 ∧
      (∀ a, Commute (π a) ρ) ∧ ∀ a, (π a*ρ).trace=τ a := by
  let π := finiteGNSMatrix τ
  let σ : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀
    ((Matrix.traceLinearMap _ ℂ ℂ).comp π.toLinearMap)
    (fun a ha => (Matrix.nonneg_iff_posSemidef.mp (map_nonneg π ha)).trace_nonneg)
  have hσ (a b : A) : σ (a*b)=σ (b*a) := by
    change (π (a*b)).trace=(π (b*a)).trace
    rw [map_mul,map_mul,Matrix.trace_mul_comm]
  have hσfaith (a : A) (ha : σ (star a*a)=0) : a=0 := by
    apply finiteGNSMatrix_injective τ hfaith
    change π a=π 0
    rw [map_zero]
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    change (π (star a*a)).trace=0 at ha
    simpa only [map_mul,map_star,Matrix.star_eq_conjTranspose] using ha
  obtain ⟨D,hD,hcentral,hpres⟩ := finite_trace_density σ τ hσ htr hσfaith
  have hnonzero : TracialGNS.vacuum τ≠0 := by
    intro hz
    have hh := TracialGNS.vacuum_norm τ hτ
    rw [hz,norm_zero] at hh
    exact zero_ne_one hh
  haveI : Nontrivial τ.GNS := ⟨⟨TracialGNS.vacuum τ,0,hnonzero⟩⟩
  refine ⟨Module.finrank ℂ τ.GNS,Module.finrank_pos,π,π D,
    finiteGNSMatrix_injective τ hfaith,map_nonneg π hD,?_,?_,?_⟩
  · have hh := hpres 1
    change (π (D*1)).trace=τ 1 at hh
    simpa only [mul_one,hτ] using hh
  · intro a
    exact (hcentral a).symm.map π
  · intro a
    rw [Matrix.trace_mul_comm,←map_mul]
    exact hpres a

end SynchronousBinary.QuantumCorrelations
