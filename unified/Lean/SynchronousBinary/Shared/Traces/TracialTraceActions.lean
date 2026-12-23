import SynchronousBinary.Shared.Traces.TracialTraceHilbert
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Analysis.InnerProductSpace.Adjoint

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
open scoped Topology ComplexOrder
variable {ι A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a)) (hτ : τ 1=1) (U : Ultrafilter ι)

theorem traceSpace_norm_mul_le (a : BoundedSequence ι A) (K : ℝ)
    (hK : ∀ i, ‖a.val i‖ ≤ K) (x : TraceQuotient τ htr (U : Filter ι)) :
    ‖traceSpaceEquiv τ htr hτ U (quotientMk τ htr (U : Filter ι) a * x)‖ ≤
      K * ‖traceSpaceEquiv τ htr hτ U x‖ := by
  obtain ⟨b, rfl⟩ := quotientMk_surjective τ htr (U : Filter ι) x
  rw [← map_mul]
  apply le_of_tendsto_of_tendsto' (traceSpace_norm_tendsto τ htr hτ U (a * b))
    ((traceSpace_norm_tendsto τ htr hτ U b).const_mul K)
  intro i
  exact (traceTwoNorm_mul_left τ (a.val i) (b.val i)).trans
    (mul_le_mul_of_nonneg_right (hK i) (norm_nonneg _))

def traceLeftLinear (x : TraceQuotient τ htr (U : Filter ι)) :
    TraceSpace τ htr hτ U →ₗ[ℂ] TraceSpace τ htr hτ U where
  toFun y := traceSpaceEquiv τ htr hτ U (x * (traceSpaceEquiv τ htr hτ U).symm y)
  map_add' y z := by rw [map_add, mul_add, map_add]
  map_smul' c y := by
    rw [map_smul, mul_smul_comm, map_smul]
    rfl

theorem traceLeft_bounded (x : TraceQuotient τ htr (U : Filter ι)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y, ‖traceLeftLinear τ htr hτ U x y‖ ≤ K * ‖y‖ := by
  obtain ⟨a, rfl⟩ := quotientMk_surjective τ htr (U : Filter ι) x
  obtain ⟨K, hK, hA⟩ := BoundedSequence.bound a
  refine ⟨K, hK, ?_⟩
  intro y
  obtain ⟨z, rfl⟩ := (traceSpaceEquiv τ htr hτ U).surjective y
  exact traceSpace_norm_mul_le τ htr hτ U a K hA z

noncomputable def traceLeft (x : TraceQuotient τ htr (U : Filter ι)) :
    TraceSpace τ htr hτ U →L[ℂ] TraceSpace τ htr hτ U :=
  (traceLeftLinear τ htr hτ U x).mkContinuous (traceLeft_bounded τ htr hτ U x).choose
    (traceLeft_bounded τ htr hτ U x).choose_spec.2

theorem traceLeft_apply (x y : TraceQuotient τ htr (U : Filter ι)) :
    traceLeft τ htr hτ U x (traceSpaceEquiv τ htr hτ U y) =
      traceSpaceEquiv τ htr hτ U (x * y) := rfl

noncomputable def leftOperator (x : TraceQuotient τ htr (U : Filter ι)) :
    TraceHilbert τ htr hτ U →L[ℂ] TraceHilbert τ htr hτ U :=
  (traceLeft τ htr hτ U x).completion

theorem leftOperator_apply (x y : TraceQuotient τ htr (U : Filter ι)) :
    leftOperator τ htr hτ U x (hilbertEmbedding τ htr hτ U y) =
      hilbertEmbedding τ htr hτ U (x * y) := by
  exact ContinuousLinearMap.completion_apply_coe (traceLeft τ htr hτ U x)
    (traceSpaceEquiv τ htr hτ U y)

theorem hilbertOperator_ext
    {S T : TraceHilbert τ htr hτ U →L[ℂ] TraceHilbert τ htr hτ U}
    (h : ∀ x, S (hilbertEmbedding τ htr hτ U x) = T (hilbertEmbedding τ htr hτ U x)) : S = T := by
  apply DFunLike.coe_injective
  apply Continuous.ext_on (hilbertEmbedding_dense τ htr hτ U) S.continuous T.continuous
  rintro _ ⟨x, rfl⟩
  exact h x

theorem leftOperator_injective : Function.Injective (leftOperator τ htr hτ U) := by
  intro x y h
  apply hilbertEmbedding_injective τ htr hτ U
  have hv := congrArg (fun T : TraceHilbert τ htr hτ U →L[ℂ] TraceHilbert τ htr hτ U =>
    T (hilbertEmbedding τ htr hτ U 1)) h
  simpa only [leftOperator_apply, mul_one] using hv

@[simp] theorem leftOperator_zero : leftOperator τ htr hτ U 0 = 0 := by
  apply hilbertOperator_ext τ htr hτ U
  intro x
  simp only [leftOperator_apply, zero_mul, map_zero, zero_apply]

@[simp] theorem leftOperator_one : leftOperator τ htr hτ U 1 = 1 := by
  apply hilbertOperator_ext τ htr hτ U
  intro x
  simp only [leftOperator_apply, one_mul, one_apply_eq_self]

theorem leftOperator_add (x y : TraceQuotient τ htr (U : Filter ι)) :
    leftOperator τ htr hτ U (x + y) = leftOperator τ htr hτ U x + leftOperator τ htr hτ U y := by
  apply hilbertOperator_ext τ htr hτ U
  intro z
  simp only [add_apply, leftOperator_apply, add_mul, map_add]

theorem leftOperator_mul (x y : TraceQuotient τ htr (U : Filter ι)) :
    leftOperator τ htr hτ U (x * y) = leftOperator τ htr hτ U x * leftOperator τ htr hτ U y := by
  apply hilbertOperator_ext τ htr hτ U
  intro z
  simp only [mul_apply_eq_comp, leftOperator_apply, mul_assoc]

theorem leftOperator_algebraMap (c : ℂ) :
    leftOperator τ htr hτ U (algebraMap ℂ (TraceQuotient τ htr (U : Filter ι)) c) =
      algebraMap ℂ (TraceHilbert τ htr hτ U →L[ℂ] TraceHilbert τ htr hτ U) c := by
  apply hilbertOperator_ext τ htr hτ U
  intro x
  rw [leftOperator_apply, ContinuousLinearMap.algebraMap_apply,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul]

theorem leftOperator_star (x : TraceQuotient τ htr (U : Filter ι)) :
    leftOperator τ htr hτ U (star x) = star (leftOperator τ htr hτ U x) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  have he :
      (fun p : TraceHilbert τ htr hτ U × TraceHilbert τ htr hτ U =>
        inner ℂ (leftOperator τ htr hτ U (star x) p.1) p.2) =
      (fun p : TraceHilbert τ htr hτ U × TraceHilbert τ htr hτ U =>
        inner ℂ p.1 (leftOperator τ htr hτ U x p.2)) := by
    apply Continuous.ext_on ((hilbertEmbedding_dense τ htr hτ U).prodMap
      (hilbertEmbedding_dense τ htr hτ U)) (by fun_prop) (by fun_prop)
    rintro _ ⟨⟨a, b⟩, rfl⟩
    simp only [Prod.map_apply, leftOperator_apply, hilbertEmbedding_inner,
      star_mul, star_star, mul_assoc]
  intro a b
  exact congrFun he (a, b)

noncomputable def leftRepresentation :
    TraceQuotient τ htr (U : Filter ι) →⋆ₐ[ℂ]
      (TraceHilbert τ htr hτ U →L[ℂ] TraceHilbert τ htr hτ U) where
  toFun := leftOperator τ htr hτ U
  map_one' := leftOperator_one τ htr hτ U
  map_mul' := leftOperator_mul τ htr hτ U
  map_zero' := leftOperator_zero τ htr hτ U
  map_add' := leftOperator_add τ htr hτ U
  commutes' := leftOperator_algebraMap τ htr hτ U
  map_star' := leftOperator_star τ htr hτ U

theorem leftRepresentation_injective : Function.Injective (leftRepresentation τ htr hτ U) :=
  leftOperator_injective τ htr hτ U

theorem leftRepresentation_apply (x y : TraceQuotient τ htr (U : Filter ι)) :
    leftRepresentation τ htr hτ U x (hilbertEmbedding τ htr hτ U y) =
      hilbertEmbedding τ htr hτ U (x * y) := leftOperator_apply τ htr hτ U x y

theorem leftRepresentation_vector_trace (x : TraceQuotient τ htr (U : Filter ι)) :
    inner ℂ (hilbertEmbedding τ htr hτ U 1)
      (leftRepresentation τ htr hτ U x (hilbertEmbedding τ htr hτ U 1)) =
        ultratrace τ htr hτ U x := by
  rw [leftRepresentation_apply, hilbertEmbedding_inner, star_one, mul_one, one_mul]

theorem leftRepresentation_cyclic :
    DenseRange (fun x => leftRepresentation τ htr hτ U x (hilbertEmbedding τ htr hτ U 1)) := by
  simpa only [leftRepresentation_apply, mul_one] using hilbertEmbedding_dense τ htr hτ U

theorem leftRepresentation_separating (x : TraceQuotient τ htr (U : Filter ι)) :
    leftRepresentation τ htr hτ U x (hilbertEmbedding τ htr hτ U 1) = 0 ↔ x = 0 := by
  rw [leftRepresentation_apply, mul_one]
  exact map_eq_zero_iff (hilbertEmbedding τ htr hτ U) (hilbertEmbedding_injective τ htr hτ U)

theorem traceSpace_norm_right_mul_le (a : BoundedSequence ι A) (K : ℝ)
    (hK : ∀ i, ‖a.val i‖ ≤ K) (x : TraceQuotient τ htr (U : Filter ι)) :
    ‖traceSpaceEquiv τ htr hτ U (x * quotientMk τ htr (U : Filter ι) a)‖ ≤
      K * ‖traceSpaceEquiv τ htr hτ U x‖ := by
  obtain ⟨b, rfl⟩ := quotientMk_surjective τ htr (U : Filter ι) x
  rw [← map_mul]
  apply le_of_tendsto_of_tendsto' (traceSpace_norm_tendsto τ htr hτ U (b * a))
    ((traceSpace_norm_tendsto τ htr hτ U b).const_mul K)
  intro i
  exact (TracialGNS.preGNS_norm_mul_right τ htr (a.val i) (b.val i)).trans
    (mul_le_mul_of_nonneg_right (hK i) (norm_nonneg _))


def traceRightLinear (x : TraceQuotient τ htr (U : Filter ι)) :
    TraceSpace τ htr hτ U →ₗ[ℂ] TraceSpace τ htr hτ U where
  toFun y := traceSpaceEquiv τ htr hτ U ((traceSpaceEquiv τ htr hτ U).symm y * x)
  map_add' y z := by rw [map_add, add_mul, map_add]
  map_smul' c y := by
    rw [map_smul, smul_mul_assoc, map_smul]
    rfl

theorem traceRight_bounded (x : TraceQuotient τ htr (U : Filter ι)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y, ‖traceRightLinear τ htr hτ U x y‖ ≤ K * ‖y‖ := by
  obtain ⟨a, rfl⟩ := quotientMk_surjective τ htr (U : Filter ι) x
  obtain ⟨K, hK, hA⟩ := BoundedSequence.bound a
  refine ⟨K, hK, ?_⟩
  intro y
  obtain ⟨z, rfl⟩ := (traceSpaceEquiv τ htr hτ U).surjective y
  exact traceSpace_norm_right_mul_le τ htr hτ U a K hA z

noncomputable def traceRight (x : TraceQuotient τ htr (U : Filter ι)) :
    TraceSpace τ htr hτ U →L[ℂ] TraceSpace τ htr hτ U :=
  (traceRightLinear τ htr hτ U x).mkContinuous (traceRight_bounded τ htr hτ U x).choose
    (traceRight_bounded τ htr hτ U x).choose_spec.2

noncomputable def rightOperator (x : TraceQuotient τ htr (U : Filter ι)) :
    TraceHilbert τ htr hτ U →L[ℂ] TraceHilbert τ htr hτ U :=
  (traceRight τ htr hτ U x).completion

theorem rightOperator_apply (x y : TraceQuotient τ htr (U : Filter ι)) :
    rightOperator τ htr hτ U x (hilbertEmbedding τ htr hτ U y) =
      hilbertEmbedding τ htr hτ U (y * x) := by
  exact ContinuousLinearMap.completion_apply_coe (traceRight τ htr hτ U x)
    (traceSpaceEquiv τ htr hτ U y)

theorem leftRight_commute (x y : TraceQuotient τ htr (U : Filter ι)) :
    Commute (leftOperator τ htr hτ U x) (rightOperator τ htr hτ U y) := by
  apply hilbertOperator_ext τ htr hτ U
  intro z
  simp only [mul_apply_eq_comp, leftOperator_apply, rightOperator_apply, mul_assoc]

theorem rightOperator_cyclic :
    DenseRange (fun x => rightOperator τ htr hτ U x (hilbertEmbedding τ htr hτ U 1)) := by
  simpa only [rightOperator_apply, one_mul] using hilbertEmbedding_dense τ htr hτ U

theorem commuting_right_separating
    (T : TraceHilbert τ htr hτ U →L[ℂ] TraceHilbert τ htr hτ U)
    (hcomm : ∀ x, Commute T (rightOperator τ htr hτ U x))
    (hzero : T (hilbertEmbedding τ htr hτ U 1) = 0) : T = 0 := by
  apply hilbertOperator_ext τ htr hτ U
  intro x
  have hx := congrArg (fun S : TraceHilbert τ htr hτ U →L[ℂ] TraceHilbert τ htr hτ U =>
    S (hilbertEmbedding τ htr hτ U 1)) (hcomm x).eq
  simpa only [mul_apply_eq_comp, rightOperator_apply, one_mul, hzero, map_zero, zero_apply] using hx

end SynchronousBinary.TracialUltrapower
