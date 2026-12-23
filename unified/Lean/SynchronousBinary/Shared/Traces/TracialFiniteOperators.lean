import SynchronousBinary.Shared.Traces.TracialWOTTrace
import SynchronousBinary.Shared.Analysis.TraceFiniteness
import SynchronousBinary.Shared.Analysis.TraceClampEstimate
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

/- Generalized from the corresponding MatrixTrace*, MatrixWOT*, MatrixFinite*,
   MatrixOperatorProduct, MatrixNormControlledRepresentatives and MatrixBoundedTraceBall
   proofs in this project, adapted from
   https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization
   revision 216c052eafb48cc89ef2c7d7061800b18962d72c (ThomGame/Analysis).
   Uses actual C-star bounded sequences and their proved trace-null quotient. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace SynchronousBinary.TracialUltrapower
open Filter
open SynchronousBinary.MatrixAnalysis
open scoped Topology ComplexOrder
variable {ι A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a)) (hτ : τ 1=1) (U : Ultrafilter ι)

noncomputable def operatorAlgebra :
    StarSubalgebra ℂ (TraceHilbert τ htr hτ U →L[ℂ] TraceHilbert τ htr hτ U) :=
  StarSubalgebra.comap (operatorToWOT τ htr hτ U) (wOTAlgebra τ htr hτ U)

instance operatorAlgebra_isClosed : IsClosed (operatorAlgebra τ htr hτ U :
    Set (TraceHilbert τ htr hτ U →L[ℂ] TraceHilbert τ htr hτ U)) :=
  (wOTAlgebra_isClosed τ htr hτ U).preimage ContinuousLinearMapWOT.continuous_ofCLM

noncomputable abbrev FiniteOperatorAlgebra := operatorAlgebra τ htr hτ U

noncomputable def operatorClosureEquiv :
    FiniteOperatorAlgebra τ htr hτ U ≃⋆ₐ[ℂ] WOTClosure τ htr hτ U where
  toFun T := ⟨ContinuousLinearMapWOT.ofCLM T.val, T.property⟩
  invFun T := ⟨T.val.toCLM, T.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

theorem operatorClosureEquiv_continuous : Continuous (operatorClosureEquiv τ htr hτ U) :=
  (ContinuousLinearMapWOT.continuous_ofCLM.comp continuous_subtype_val).subtype_mk _

noncomputable def finiteEmbedding :
    TraceQuotient τ htr (U : Filter ι) →⋆ₐ[ℂ] FiniteOperatorAlgebra τ htr hτ U :=
  (operatorClosureEquiv τ htr hτ U).symm.toStarAlgHom.comp (wOTEmbedding τ htr hτ U)

theorem finiteEmbedding_injective : Function.Injective (finiteEmbedding τ htr hτ U) :=
  (operatorClosureEquiv τ htr hτ U).symm.injective.comp (wOTEmbedding_injective τ htr hτ U)

noncomputable def finiteTrace : FiniteOperatorAlgebra τ htr hτ U →L[ℂ] ℂ :=
  (wOTTrace τ htr hτ U).comp
    ⟨(operatorClosureEquiv τ htr hτ U).toStarAlgHom.toAlgHom.toLinearMap,
      operatorClosureEquiv_continuous τ htr hτ U⟩

@[simp] theorem finiteTrace_one : finiteTrace τ htr hτ U 1 = 1 := by
  change wOTTrace τ htr hτ U (operatorClosureEquiv τ htr hτ U 1) = 1
  rw [map_one, wOTTrace_one]

theorem finiteTrace_embedding (x : TraceQuotient τ htr (U : Filter ι)) :
    finiteTrace τ htr hτ U (finiteEmbedding τ htr hτ U x) = ultratrace τ htr hτ U x := by
  exact wOTTrace_embedding τ htr hτ U x

theorem finiteTrace_mul_comm (S T : FiniteOperatorAlgebra τ htr hτ U) :
    finiteTrace τ htr hτ U (S * T) = finiteTrace τ htr hτ U (T * S) := by
  change wOTTrace τ htr hτ U (operatorClosureEquiv τ htr hτ U (S * T)) =
    wOTTrace τ htr hτ U (operatorClosureEquiv τ htr hτ U (T * S))
  rw [map_mul (operatorClosureEquiv τ htr hτ U) S T,
    map_mul (operatorClosureEquiv τ htr hτ U) T S, wOTTrace_mul_comm]

theorem finiteTrace_star (T : FiniteOperatorAlgebra τ htr hτ U) :
    finiteTrace τ htr hτ U (star T) = star (finiteTrace τ htr hτ U T) := by
  change wOTTrace τ htr hτ U (operatorClosureEquiv τ htr hτ U (star T)) = _
  rw [map_star, wOTTrace_star]
  rfl

theorem finiteTrace_gram_nonneg (T : FiniteOperatorAlgebra τ htr hτ U) :
    0 ≤ (finiteTrace τ htr hτ U (star T * T)).re := by
  change 0 ≤ (wOTTrace τ htr hτ U (operatorClosureEquiv τ htr hτ U (star T * T))).re
  rw [map_mul, map_star]
  exact wOTTrace_gram_nonneg τ htr hτ U _

theorem finiteTrace_faithful (T : FiniteOperatorAlgebra τ htr hτ U) :
    finiteTrace τ htr hτ U (star T * T) = 0 ↔ T = 0 := by
  change wOTTrace τ htr hτ U (operatorClosureEquiv τ htr hτ U (star T * T)) = 0 ↔ T = 0
  rw [map_mul, map_star, wOTTrace_faithful]
  exact map_eq_zero_iff (operatorClosureEquiv τ htr hτ U) (operatorClosureEquiv τ htr hτ U).injective

theorem finite_isometry_unitary (T : FiniteOperatorAlgebra τ htr hτ U)
    (hT : star T * T = 1) : T * star T = 1 :=
  mul_star_eq_one_of_faithful_trace (finiteTrace τ htr hτ U).toLinearMap.toAddMonoidHom
    (finiteTrace_mul_comm τ htr hτ U) (fun a => (finiteTrace_faithful τ htr hτ U a).mp) T hT

theorem finite_mem_unitary_iff (T : FiniteOperatorAlgebra τ htr hτ U) :
    T ∈ unitary (FiniteOperatorAlgebra τ htr hτ U) ↔ star T * T = 1 := by
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, finite_isometry_unitary τ htr hτ U T h⟩

theorem unitVector_norm : ‖hilbertEmbedding τ htr hτ U 1‖ = 1 := by
  change ‖((traceSpaceEquiv τ htr hτ U 1 : TraceSpace τ htr hτ U) : TraceHilbert τ htr hτ U)‖ = 1
  rw [UniformSpace.Completion.norm_coe, traceSpace_norm]
  simp only [star_one, one_mul, ultratrace_one, Complex.one_re, Real.sqrt_one]

instance finiteOperatorAlgebra_nontrivial : Nontrivial (FiniteOperatorAlgebra τ htr hτ U) := by
  apply nontrivial_of_ne (1 : FiniteOperatorAlgebra τ htr hτ U) 0
  intro h
  have ht := congrArg (finiteTrace τ htr hτ U) h
  rw [finiteTrace_one, map_zero] at ht
  exact one_ne_zero ht

theorem finiteTrace_norm_le (T : FiniteOperatorAlgebra τ htr hτ U) :
    ‖finiteTrace τ htr hτ U T‖ ≤ ‖T‖ := by
  change ‖inner ℂ (hilbertEmbedding τ htr hτ U 1)
    (T.val (hilbertEmbedding τ htr hτ U 1))‖ ≤ ‖T.val‖
  calc
    _ ≤ ‖hilbertEmbedding τ htr hτ U 1‖ * ‖T.val (hilbertEmbedding τ htr hτ U 1)‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖hilbertEmbedding τ htr hτ U 1‖ *
        (‖T.val‖ * ‖hilbertEmbedding τ htr hτ U 1‖) :=
      mul_le_mul_of_nonneg_left (T.val.le_opNorm _) (norm_nonneg _)
    _ = ‖T.val‖ := by rw [unitVector_norm, mul_one, one_mul]

theorem finiteTrace_norm : ‖finiteTrace τ htr hτ U‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro T
    simpa only [one_mul] using finiteTrace_norm_le τ htr hτ U T
  · have h := (finiteTrace τ htr hτ U).le_opNorm (1 : FiniteOperatorAlgebra τ htr hτ U)
    simpa only [finiteTrace_one, norm_one, mul_one] using h

theorem finiteTrace_nonneg (T : FiniteOperatorAlgebra τ htr hτ U) (hT : 0 ≤ T) :
    0 ≤ finiteTrace τ htr hτ U T := by
  have hp : T.val.IsPositive := (ContinuousLinearMap.nonneg_iff_isPositive T.val).mp hT
  exact hp.inner_nonneg_right (hilbertEmbedding τ htr hτ U 1)

noncomputable def finitePositiveTrace : FiniteOperatorAlgebra τ htr hτ U →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (finiteTrace τ htr hτ U).toLinearMap (finiteTrace_nonneg τ htr hτ U)

theorem finiteTrace_monotone : Monotone (finiteTrace τ htr hτ U) :=
  (finitePositiveTrace τ htr hτ U).monotone

theorem finiteTrace_wot_tendsto {κ : Type*} {L : Filter κ}
    {f : κ → FiniteOperatorAlgebra τ htr hτ U} {T : FiniteOperatorAlgebra τ htr hτ U}
    (hf : Tendsto (fun i => ContinuousLinearMapWOT.ofCLM (f i).val) L
      (𝓝 (ContinuousLinearMapWOT.ofCLM T.val))) :
    Tendsto (fun i => finiteTrace τ htr hτ U (f i)) L (𝓝 (finiteTrace τ htr hτ U T)) :=
  (vectorTrace_continuous τ htr hτ U).continuousAt.tendsto.comp hf

instance finiteOperatorAlgebra_starOrderedRing : StarOrderedRing (FiniteOperatorAlgebra τ htr hτ U) := by
  apply StarOrderedRing.of_nonneg_iff'
  · intro x y h z
    simpa only [add_comm] using add_le_add_left h z
  · intro a
    constructor
    · intro ha
      have hs : CFC.sqrt a.val∈operatorAlgebra τ htr hτ U := by
        rw [CFC.sqrt_eq_real_sqrt a.val (show 0≤a.val from ha)]
        exact cfcₙ_mem (𝕜' := ℂ) Real.sqrt a.property
      refine ⟨⟨CFC.sqrt a.val,hs⟩,?_⟩
      apply Subtype.ext
      change a.val=star (CFC.sqrt a.val)*CFC.sqrt a.val
      rw [(CFC.sqrt_nonneg a.val).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self a.val (show 0≤a.val from ha)]
    · rintro ⟨b,rfl⟩
      exact star_mul_self_nonneg b.val

noncomputable def finiteVector :
    FiniteOperatorAlgebra τ htr hτ U →ₗ[ℂ] TraceHilbert τ htr hτ U where
  toFun T := T.val (hilbertEmbedding τ htr hτ U 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finiteVector_embedding (x : TraceQuotient τ htr (U : Filter ι)) :
    finiteVector τ htr hτ U (finiteEmbedding τ htr hτ U x) = hilbertEmbedding τ htr hτ U x := by
  change leftRepresentation τ htr hτ U x (hilbertEmbedding τ htr hτ U 1) = _
  rw [leftRepresentation_apply, mul_one]

theorem finiteVector_inner (S T : FiniteOperatorAlgebra τ htr hτ U) :
    inner ℂ (finiteVector τ htr hτ U S) (finiteVector τ htr hτ U T) =
      finiteTrace τ htr hτ U (star S * T) := by
  change inner ℂ (S.val (hilbertEmbedding τ htr hτ U 1)) (T.val (hilbertEmbedding τ htr hτ U 1)) =
    inner ℂ (hilbertEmbedding τ htr hτ U 1)
      ((star S.val) (T.val (hilbertEmbedding τ htr hτ U 1)))
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem finiteVector_eq_zero_iff (T : FiniteOperatorAlgebra τ htr hτ U) :
    finiteVector τ htr hτ U T = 0 ↔ T = 0 := by
  constructor
  · intro h
    apply (finiteTrace_faithful τ htr hτ U T).mp
    rw [← finiteVector_inner, h, inner_zero_left]
  · rintro rfl
    exact map_zero _

theorem finiteVector_injective : Function.Injective (finiteVector τ htr hτ U) := by
  intro S T h
  apply sub_eq_zero.mp
  apply (finiteVector_eq_zero_iff τ htr hτ U (S - T)).mp
  rw [map_sub, h, sub_self]

noncomputable def finiteRealTrace : FiniteOperatorAlgebra τ htr hτ U →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp ((finiteTrace τ htr hτ U).toLinearMap.restrictScalars ℝ)

theorem finiteRealTrace_nonneg (T : FiniteOperatorAlgebra τ htr hτ U) (hT : 0 ≤ T) :
    0 ≤ finiteRealTrace τ htr hτ U T :=
  (finiteTrace_nonneg τ htr hτ U T hT).1

theorem finiteRealTrace_mul_comm (S T : FiniteOperatorAlgebra τ htr hτ U) :
    finiteRealTrace τ htr hτ U (S * T) = finiteRealTrace τ htr hτ U (T * S) :=
  congrArg Complex.re (finiteTrace_mul_comm τ htr hτ U S T)

theorem finiteRealTrace_gram (T : FiniteOperatorAlgebra τ htr hτ U) :
    finiteRealTrace τ htr hτ U (star T * T) = ‖finiteVector τ htr hτ U T‖ ^ 2 := by
  change (finiteTrace τ htr hτ U (star T * T)).re = _
  rw [← finiteVector_inner]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (finiteVector τ htr hτ U T)

theorem finiteVector_star_norm (T : FiniteOperatorAlgebra τ htr hτ U) :
    ‖finiteVector τ htr hτ U (star T)‖ = ‖finiteVector τ htr hτ U T‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← finiteRealTrace_gram, ← finiteRealTrace_gram, star_star, finiteRealTrace_mul_comm]

theorem finiteVector_realPart_norm_le (T : FiniteOperatorAlgebra τ htr hτ U) :
    ‖finiteVector τ htr hτ U (realPart T)‖ ≤ ‖finiteVector τ htr hτ U T‖ := by
  rw [realPart_apply_coe, LinearMap.map_smul_of_tower, map_add, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹)]
  have h := norm_add_le (finiteVector τ htr hτ U T) (finiteVector τ htr hτ U (star T))
  rw [finiteVector_star_norm] at h
  linarith

theorem finiteRealTrace_selfAdjoint_square (T : FiniteOperatorAlgebra τ htr hτ U)
    (hT : IsSelfAdjoint T) : finiteRealTrace τ htr hτ U (T * T) = ‖finiteVector τ htr hτ U T‖ ^ 2 := by
  simpa only [hT.star_eq] using finiteRealTrace_gram τ htr hτ U T

theorem finiteVector_realPart_dist_le (S T : FiniteOperatorAlgebra τ htr hτ U)
    (hT : IsSelfAdjoint T) :
    dist (finiteVector τ htr hτ U (realPart S)) (finiteVector τ htr hτ U T) ≤
      dist (finiteVector τ htr hτ U S) (finiteVector τ htr hτ U T) := by
  have h := finiteVector_realPart_norm_le τ htr hτ U (S - T)
  have hp : (realPart (S - T) : FiniteOperatorAlgebra τ htr hτ U) = (realPart S : FiniteOperatorAlgebra τ htr hτ U) - T := by
    rw [map_sub]
    change (realPart S : FiniteOperatorAlgebra τ htr hτ U) - (realPart T : FiniteOperatorAlgebra τ htr hτ U) = _
    rw [hT.coe_realPart]
  rw [hp, map_sub, map_sub] at h
  simpa only [dist_eq_norm] using h

theorem finiteVector_clamp_dist_le (K : ℝ) (hK : 0 ≤ K)
    (S T : FiniteOperatorAlgebra τ htr hτ U) (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
    (hbound : ‖T‖ ≤ K) :
    dist (finiteVector τ htr hτ U (cstarNormClamp K S)) (finiteVector τ htr hτ U T) ≤
      dist (finiteVector τ htr hτ U S) (finiteVector τ htr hτ U T) := by
  have h := trace_clamp_sq_sub_le (finiteRealTrace τ htr hτ U) (finiteRealTrace_nonneg τ htr hτ U)
    (finiteRealTrace_mul_comm τ htr hτ U) K hK S T hS hT hbound
  rw [finiteRealTrace_selfAdjoint_square τ htr hτ U _ ((cstarNormClamp_selfAdjoint K S).sub hT),
    finiteRealTrace_selfAdjoint_square τ htr hτ U _ (hS.sub hT), map_sub, map_sub] at h
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  simpa only [dist_eq_norm] using h


open scoped ENNReal

end SynchronousBinary.TracialUltrapower
