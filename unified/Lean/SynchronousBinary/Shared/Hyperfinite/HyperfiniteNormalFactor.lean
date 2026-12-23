import SynchronousBinary.Shared.Hyperfinite.HyperfiniteNormalDefinitions
import SynchronousBinary.Shared.Hyperfinite.HyperfiniteStageQuotient

/-! Concrete hyperfinite ultrapower construction and matrix representatives. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace SynchronousBinary.Hyperfinite
open Filter
open SynchronousBinary.MatrixAnalysis
open scoped Topology ComplexOrder
open scoped MatrixOrder Matrix.Norms.L2Operator

theorem ultrapowerNormalTrace_one : ultrapowerNormalTrace 1=1 :=
  TracialUltrapower.finiteTrace_one trace trace_cyclic trace_one (hyperfilter ℕ)

theorem ultrapowerNormalTrace_cyclic (a b : ultrapowerAlgebra.toStarSubalgebra) :
    ultrapowerNormalTrace (a*b)=ultrapowerNormalTrace (b*a) :=
  TracialUltrapower.finiteTrace_mul_comm trace trace_cyclic trace_one (hyperfilter ℕ) a b

theorem ultrapowerNormalTrace_faithful (a : ultrapowerAlgebra.toStarSubalgebra)
    (ha : ultrapowerNormalTrace (star a*a)=0) : a=0 :=
  (TracialUltrapower.finiteTrace_faithful trace trace_cyclic trace_one (hyperfilter ℕ) a).mp ha

theorem ultrapower_equiv_isFactor {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : VonNeumannAlgebra K) (F : Ultrapower ≃⋆ₐ[ℂ] M.toStarSubalgebra) :
    VonNeumannFactor.IsFactor M := by
  intro z hz
  have hc : ∀ y, Commute (F.symm z) y := by
    intro y
    apply F.injective
    change F (F.symm z*y)=F (y*F.symm z)
    rw [map_mul F,map_mul F,F.apply_symm_apply]
    exact (hz (F y)).eq
  refine ⟨ultrapowerTrace (F.symm z),?_⟩
  have he := congrArg F (ultrapower_center_scalar (F.symm z) hc)
  simpa only [F.apply_symm_apply,map_smul,map_one] using he

theorem ultrapowerAlgebra_isFactor : VonNeumannFactor.IsFactor ultrapowerAlgebra :=
  ultrapower_equiv_isFactor ultrapowerAlgebra ultrapowerEquiv

def ultrapowerDiagonal : R.toStarSubalgebra →⋆ₐ[ℂ] ultrapowerAlgebra.toStarSubalgebra :=
  ultrapowerEquiv.toStarAlgHom.comp diagonal

theorem ultrapowerDiagonal_injective : Function.Injective ultrapowerDiagonal :=
  ultrapowerEquiv.injective.comp diagonal_injective

theorem ultrapowerDiagonal_trace (a : R.toStarSubalgebra) :
    ultrapowerNormalTrace (ultrapowerDiagonal a)=trace a :=
  (ultrapowerEquiv_trace (diagonal a)).trans (diagonal_trace a)

theorem ultrapower_small_projection (ε : ℝ) (hε : 0<ε) :
    ∃ E : ultrapowerAlgebra.toStarSubalgebra,
      IsStarProjection E ∧ E≠0 ∧ (ultrapowerNormalTrace E).re<ε := by
  obtain ⟨E,hE,hE0,hEt⟩ := HyperfiniteConstruction.small_stage_projection
    (hyperfilter ℕ) Nat.hyperfilter_le_atTop ε hε
  refine ⟨ultrapowerDiagonal E,hE.map ultrapowerDiagonal,?_,?_⟩
  · intro hz
    apply hE0
    apply ultrapowerDiagonal_injective
    exact hz.trans (map_zero ultrapowerDiagonal).symm
  · exact (congrArg Complex.re (ultrapowerDiagonal_trace E)).trans_lt hEt

theorem factor_diffuse_of_small_projections {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : VonNeumannAlgebra K) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hfaith : ∀ a, τ (star a*a)=0 → a=0)
    (hfac : VonNeumannFactor.IsFactor M)
    (hsmall : ∀ ε : ℝ, 0<ε → ∃ E : M.toStarSubalgebra,
      IsStarProjection E ∧ E≠0 ∧ (τ E).re<ε) : VonNeumannProjection.Diffuse M := by
  intro P hP hP0
  have hpnonneg : 0≤τ P := τ.map_nonneg hP.nonneg
  have hpzero : τ P≠0 := by
    intro h
    apply hP0
    apply hfaith P
    rw [hP.isSelfAdjoint.star_eq,hP.isIdempotentElem.eq]
    exact h
  have hp : 0<(τ P).re := by
    apply lt_of_le_of_ne hpnonneg.1
    intro h
    apply hpzero
    exact Complex.ext h.symm hpnonneg.2.symm
  obtain ⟨E,hE,hE0,hEt⟩ := hsmall (τ P).re hp
  obtain ⟨V,hV0,hVi,hVf,hVE,hVP,hV⟩ := VonNeumannFactor.nonzero_corner_partial_isometry
    M hfac P E hP hE hP0 hE0
  refine ⟨V*star V,hVf,hVP,?_,?_⟩
  · intro hz
    apply hV0
    apply hfaith V
    rw [htr,hz,map_zero]
  · intro heq
    have hle : (τ (star V*V)).re≤(τ E).re := (τ.monotone hVE).1
    have hcyc := congrArg Complex.re (htr (star V) V)
    rw [heq] at hcyc
    exact (not_le_of_gt hEt) (hcyc ▸ hle)

theorem ultrapowerAlgebra_diffuse : VonNeumannProjection.Diffuse ultrapowerAlgebra :=
  factor_diffuse_of_small_projections ultrapowerAlgebra ultrapowerNormalTrace
    ultrapowerNormalTrace_cyclic ultrapowerNormalTrace_faithful ultrapowerAlgebra_isFactor
    ultrapower_small_projection

end SynchronousBinary.Hyperfinite
