import SynchronousBinary.Shared.Traces.TracialTraceActions
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Topology.Algebra.StarSubalgebra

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

noncomputable def operatorToWOT :
    (TraceHilbert τ htr hτ U →L[ℂ] TraceHilbert τ htr hτ U) →⋆ₐ[ℂ]
      (TraceHilbert τ htr hτ U →WOT[ℂ] TraceHilbert τ htr hτ U) where
  toAlgHom := (ContinuousLinearMapWOT.algEquiv ℂ).symm.toAlgHom
  map_star' _ := rfl

noncomputable def leftWOTRepresentation :
    TraceQuotient τ htr (U : Filter ι) →⋆ₐ[ℂ]
      (TraceHilbert τ htr hτ U →WOT[ℂ] TraceHilbert τ htr hτ U) :=
  (operatorToWOT τ htr hτ U).comp (leftRepresentation τ htr hτ U)

theorem leftWOTRepresentation_apply (x : TraceQuotient τ htr (U : Filter ι))
    (v : TraceHilbert τ htr hτ U) :
    leftWOTRepresentation τ htr hτ U x v = leftRepresentation τ htr hτ U x v := rfl

noncomputable def wOTAlgebra :
    StarSubalgebra ℂ (TraceHilbert τ htr hτ U →WOT[ℂ] TraceHilbert τ htr hτ U) :=
  (leftWOTRepresentation τ htr hτ U).range.topologicalClosure

theorem wOTAlgebra_isClosed : IsClosed (wOTAlgebra τ htr hτ U :
    Set (TraceHilbert τ htr hτ U →WOT[ℂ] TraceHilbert τ htr hτ U)) :=
  StarSubalgebra.isClosed_topologicalClosure _

theorem leftWOTRepresentation_mem (x : TraceQuotient τ htr (U : Filter ι)) :
    leftWOTRepresentation τ htr hτ U x ∈ wOTAlgebra τ htr hτ U :=
  StarSubalgebra.le_topologicalClosure _ ⟨x, rfl⟩

noncomputable abbrev WOTClosure := wOTAlgebra τ htr hτ U

noncomputable def wOTEmbedding :
    TraceQuotient τ htr (U : Filter ι) →⋆ₐ[ℂ] WOTClosure τ htr hτ U :=
  (leftWOTRepresentation τ htr hτ U).codRestrict (wOTAlgebra τ htr hτ U)
    (leftWOTRepresentation_mem τ htr hτ U)

theorem wOTEmbedding_injective : Function.Injective (wOTEmbedding τ htr hτ U) := by
  intro x y h
  apply leftRepresentation_injective τ htr hτ U
  exact congrArg (fun T : WOTClosure τ htr hτ U => T.val.toCLM) h

theorem wOT_commutes_right
    (T : TraceHilbert τ htr hτ U →WOT[ℂ] TraceHilbert τ htr hτ U)
    (hT : T ∈ wOTAlgebra τ htr hτ U) (x : TraceQuotient τ htr (U : Filter ι)) :
    Commute T (ContinuousLinearMapWOT.ofCLM (rightOperator τ htr hτ U x)) := by
  change T ∈ closure ((leftWOTRepresentation τ htr hτ U).range : Set _) at hT
  apply (closure_minimal (t := {S | Commute S (ContinuousLinearMapWOT.ofCLM
    (rightOperator τ htr hτ U x))}) ?_ ?_) hT
  · rintro _ ⟨a, rfl⟩
    exact congrArg ContinuousLinearMapWOT.ofCLM (leftRight_commute τ htr hτ U a x).eq
  · exact isClosed_eq (continuous_mul_const _) (continuous_const_mul _)

theorem wOT_separating
    (T : TraceHilbert τ htr hτ U →WOT[ℂ] TraceHilbert τ htr hτ U)
    (hT : T ∈ wOTAlgebra τ htr hτ U)
    (hzero : T (hilbertEmbedding τ htr hτ U 1) = 0) : T = 0 := by
  apply ContinuousLinearMapWOT.toCLM_injective
  apply commuting_right_separating τ htr hτ U T.toCLM ?_ hzero
  intro x
  exact congrArg ContinuousLinearMapWOT.toCLM (wOT_commutes_right τ htr hτ U T hT x).eq

noncomputable def vectorTrace :
    (TraceHilbert τ htr hτ U →WOT[ℂ] TraceHilbert τ htr hτ U) →ₗ[ℂ] ℂ where
  toFun T := inner ℂ (hilbertEmbedding τ htr hτ U 1) (T (hilbertEmbedding τ htr hτ U 1))
  map_add' S T := by
    rw [ContinuousLinearMapWOT.add_apply, inner_add_right]
  map_smul' c T := by
    simp only [ContinuousLinearMapWOT.smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul]

theorem vectorTrace_continuous : Continuous (vectorTrace τ htr hτ U) := by
  exact ContinuousLinearMapWOT.continuous_inner_apply continuous_id
    (hilbertEmbedding τ htr hτ U 1) (hilbertEmbedding τ htr hτ U 1)

theorem vectorTrace_representation (x : TraceQuotient τ htr (U : Filter ι)) :
    vectorTrace τ htr hτ U (leftWOTRepresentation τ htr hτ U x) =
      ultratrace τ htr hτ U x := leftRepresentation_vector_trace τ htr hτ U x

@[simp] theorem vectorTrace_one : vectorTrace τ htr hτ U 1 = 1 := by
  rw [← map_one (leftWOTRepresentation τ htr hτ U), vectorTrace_representation,
    ultratrace_one]

theorem vectorTrace_star
    (T : TraceHilbert τ htr hτ U →WOT[ℂ] TraceHilbert τ htr hτ U) :
    vectorTrace τ htr hτ U (star T) = star (vectorTrace τ htr hτ U T) := by
  change inner ℂ _ ((star T.toCLM) _) = star (inner ℂ _ (T.toCLM _))
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm _ _).symm

theorem vectorTrace_gram
    (T : TraceHilbert τ htr hτ U →WOT[ℂ] TraceHilbert τ htr hτ U) :
    vectorTrace τ htr hτ U (star T * T) =
      inner ℂ (T (hilbertEmbedding τ htr hτ U 1)) (T (hilbertEmbedding τ htr hτ U 1)) := by
  change inner ℂ _ ((star T.toCLM) (T.toCLM _)) = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem vectorTrace_mul_comm
    (S T : TraceHilbert τ htr hτ U →WOT[ℂ] TraceHilbert τ htr hτ U)
    (hS : S ∈ wOTAlgebra τ htr hτ U) (hT : T ∈ wOTAlgebra τ htr hτ U) :
    vectorTrace τ htr hτ U (S * T) = vectorTrace τ htr hτ U (T * S) := by
  change S ∈ closure ((leftWOTRepresentation τ htr hτ U).range : Set _) at hS
  change T ∈ closure ((leftWOTRepresentation τ htr hτ U).range : Set _) at hT
  have hc := vectorTrace_continuous τ htr hτ U
  apply (closure_minimal (t := {S | vectorTrace τ htr hτ U (S * T) =
    vectorTrace τ htr hτ U (T * S)}) ?_
      (isClosed_eq (hc.comp (continuous_mul_const T)) (hc.comp (continuous_const_mul T)))) hS
  rintro _ ⟨a, rfl⟩
  apply (closure_minimal (t := {T | vectorTrace τ htr hτ U
      (leftWOTRepresentation τ htr hτ U a * T) =
    vectorTrace τ htr hτ U (T * leftWOTRepresentation τ htr hτ U a)}) ?_
      (isClosed_eq (hc.comp (continuous_const_mul _)) (hc.comp (continuous_mul_const _)))) hT
  rintro _ ⟨b, rfl⟩
  change vectorTrace τ htr hτ U
    (leftWOTRepresentation τ htr hτ U a * leftWOTRepresentation τ htr hτ U b) =
      vectorTrace τ htr hτ U
        (leftWOTRepresentation τ htr hτ U b * leftWOTRepresentation τ htr hτ U a)
  rw [← map_mul, ← map_mul, vectorTrace_representation, vectorTrace_representation,
    ultratrace_mul_comm]

noncomputable def wOTTrace : WOTClosure τ htr hτ U →L[ℂ] ℂ where
  toFun T := vectorTrace τ htr hτ U T.val
  map_add' S T := (vectorTrace τ htr hτ U).map_add S.val T.val
  map_smul' c T := (vectorTrace τ htr hτ U).map_smul c T.val
  cont := (vectorTrace_continuous τ htr hτ U).comp continuous_subtype_val

@[simp] theorem wOTTrace_one : wOTTrace τ htr hτ U 1 = 1 := vectorTrace_one τ htr hτ U

theorem wOTTrace_embedding (x : TraceQuotient τ htr (U : Filter ι)) :
    wOTTrace τ htr hτ U (wOTEmbedding τ htr hτ U x) = ultratrace τ htr hτ U x :=
  vectorTrace_representation τ htr hτ U x

theorem wOTTrace_star (T : WOTClosure τ htr hτ U) :
    wOTTrace τ htr hτ U (star T) = star (wOTTrace τ htr hτ U T) :=
  vectorTrace_star τ htr hτ U T.val

theorem wOTTrace_mul_comm (S T : WOTClosure τ htr hτ U) :
    wOTTrace τ htr hτ U (S * T) = wOTTrace τ htr hτ U (T * S) :=
  vectorTrace_mul_comm τ htr hτ U S.val T.val S.property T.property

theorem wOTTrace_gram_nonneg (T : WOTClosure τ htr hτ U) :
    0 ≤ (wOTTrace τ htr hτ U (star T * T)).re := by
  change 0 ≤ (vectorTrace τ htr hτ U (star T.val * T.val)).re
  rw [vectorTrace_gram]
  exact inner_self_nonneg (𝕜 := ℂ)

theorem wOTTrace_gram_im (T : WOTClosure τ htr hτ U) :
    (wOTTrace τ htr hτ U (star T * T)).im = 0 := by
  change (vectorTrace τ htr hτ U (star T.val * T.val)).im = 0
  rw [vectorTrace_gram]
  exact inner_self_im (𝕜 := ℂ) (T.val (hilbertEmbedding τ htr hτ U 1))

theorem wOTTrace_faithful (T : WOTClosure τ htr hτ U) :
    wOTTrace τ htr hτ U (star T * T) = 0 ↔ T = 0 := by
  constructor
  · intro hT
    change vectorTrace τ htr hτ U (star T.val * T.val) = 0 at hT
    rw [vectorTrace_gram, inner_self_eq_zero] at hT
    exact Subtype.ext (wOT_separating τ htr hτ U T.val T.property hT)
  · rintro rfl
    simp only [mul_zero, map_zero]

end SynchronousBinary.TracialUltrapower
