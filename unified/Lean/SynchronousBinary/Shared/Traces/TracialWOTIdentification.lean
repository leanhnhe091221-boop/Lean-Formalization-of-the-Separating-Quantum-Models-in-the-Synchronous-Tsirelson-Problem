import SynchronousBinary.Shared.Traces.TracialNormRepresentatives
import SynchronousBinary.Shared.Traces.TracialTraceBalls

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
variable [Nontrivial A]

theorem finite_selfAdjoint_trace_approximation (T : FiniteOperatorAlgebra τ htr hτ U)
    (hT : IsSelfAdjoint T) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : TraceQuotient τ htr (U : Filter ι), IsSelfAdjoint x ∧
      dist (hilbertEmbedding τ htr hτ U x) (finiteVector τ htr hτ U T) < ε := by
  obtain ⟨x, hx⟩ := (hilbertEmbedding_dense τ htr hτ U).exists_dist_lt
    (finiteVector τ htr hτ U T) hε
  refine ⟨realPart x, (realPart x).property, ?_⟩
  have h := finiteVector_realPart_dist_le τ htr hτ U (finiteEmbedding τ htr hτ U x) T hT
  rw [← map_realPart (finiteEmbedding τ htr hτ U) x, finiteVector_embedding,
    finiteVector_embedding] at h
  exact h.trans_lt (by simpa only [dist_comm] using hx)

theorem finite_selfAdjoint_bounded_trace_approximation
    (T : FiniteOperatorAlgebra τ htr hτ U) (hT : IsSelfAdjoint T)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ‖T‖ ≤ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ bseq : BoundedSequence ι A, IsSelfAdjoint bseq ∧ (∀ i, ‖(bseq.val i)‖ ≤ K) ∧
      dist (hilbertEmbedding τ htr hτ U (quotientMk τ htr (U : Filter ι) bseq))
        (finiteVector τ htr hτ U T) < ε := by
  obtain ⟨x, hx, hdist⟩ := finite_selfAdjoint_trace_approximation τ htr hτ U T hT ε hε
  obtain ⟨a, hAs, _, hAx⟩ := exists_matrixSelfAdjointRepresentative_bounded τ htr hτ U x hx
    ‖leftRepresentation τ htr hτ U x‖ (norm_nonneg _) le_rfl
  let p := ((operatorProductEquiv (ι := ι) (A := A))).symm a
  have hp : IsSelfAdjoint p := hAs.map ((operatorProductEquiv (ι := ι) (A := A))).symm
  let b := cstarNormClamp K p
  let bseq := (operatorProductEquiv (ι := ι) (A := A)) b
  have hB : IsSelfAdjoint bseq := (cstarNormClamp_selfAdjoint K p).map ((operatorProductEquiv (ι := ι) (A := A)))
  have hb : ∀ i, ‖(bseq.val i)‖ ≤ K := fun i =>
    (operatorProduct_apply_norm_le b i).trans (cstarNormClamp_norm_le K hK p)
  have hpx : productToFinite τ htr hτ U p = finiteEmbedding τ htr hτ U x := by
    rw [productToFinite_apply, show (operatorProductEquiv (ι := ι) (A := A)) p = a from
      ((operatorProductEquiv (ι := ι) (A := A))).apply_symm_apply a, hAx]
  have hclip : finiteEmbedding τ htr hτ U (quotientMk τ htr (U : Filter ι) bseq) =
      cstarNormClamp K (finiteEmbedding τ htr hτ U x) := by
    change productToFinite τ htr hτ U (cstarNormClamp K p) = _
    rw [map_cstarNormClamp _ K p hp, hpx]
  refine ⟨bseq, hB, hb, ?_⟩
  have hc := finiteVector_clamp_dist_le τ htr hτ U K hK (finiteEmbedding τ htr hτ U x) T
    (hx.map (finiteEmbedding τ htr hτ U)) hT hbound
  rw [← hclip, finiteVector_embedding, finiteVector_embedding] at hc
  exact hc.trans_lt hdist

section NatIdentification


open Filter
open scoped Topology

variable (U : Ultrafilter Nat)

theorem finite_selfAdjoint_vector_mem_traceBall (hU : (U : Filter Nat) ≤ atTop)
    (T : FiniteOperatorAlgebra τ htr hτ U) (hT : IsSelfAdjoint T)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ‖T‖ ≤ K) :
    finiteVector τ htr hτ U T ∈ boundedTraceBall τ htr hτ U K := by
  rw [← (boundedTraceBall_isClosed τ htr hτ U hU K hK).closure_eq]
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨bseq, _, hB, hdist⟩ := finite_selfAdjoint_bounded_trace_approximation τ htr hτ U T hT K hK hbound ε hε
  exact ⟨hilbertEmbedding τ htr hτ U (quotientMk τ htr (U : Filter Nat) bseq),
    ⟨bseq, hB, rfl⟩, by simpa only [dist_comm] using hdist⟩

theorem finite_selfAdjoint_has_preimage (hU : (U : Filter Nat) ≤ atTop)
    (T : FiniteOperatorAlgebra τ htr hτ U) (hT : IsSelfAdjoint T) :
    ∃ x : TraceQuotient τ htr (U : Filter Nat), finiteEmbedding τ htr hτ U x = T := by
  obtain ⟨bseq, _, hB⟩ := finite_selfAdjoint_vector_mem_traceBall τ htr hτ U hU T hT
    ‖T‖ (norm_nonneg _) le_rfl
  refine ⟨quotientMk τ htr (U : Filter Nat) bseq, ?_⟩
  apply finiteVector_injective τ htr hτ U
  rw [finiteVector_embedding]
  exact hB

theorem finiteEmbedding_surjective (hU : (U : Filter Nat) ≤ atTop) :
    Function.Surjective (finiteEmbedding τ htr hτ U) := by
  intro T
  obtain ⟨x, hx⟩ := finite_selfAdjoint_has_preimage τ htr hτ U hU (realPart T) (realPart T).property
  obtain ⟨y, hy⟩ := finite_selfAdjoint_has_preimage τ htr hτ U hU (imaginaryPart T) (imaginaryPart T).property
  refine ⟨x + Complex.I • y, ?_⟩
  rw [map_add, map_smul, hx, hy, realPart_add_I_smul_imaginaryPart]

noncomputable def finiteEquiv (hU : (U : Filter Nat) ≤ atTop) :
    TraceQuotient τ htr (U : Filter Nat) ≃⋆ₐ[ℂ] FiniteOperatorAlgebra τ htr hτ U :=
  StarAlgEquiv.ofBijective (finiteEmbedding τ htr hτ U)
    ⟨finiteEmbedding_injective τ htr hτ U, finiteEmbedding_surjective τ htr hτ U hU⟩

@[simp] theorem finiteEquiv_apply (hU : (U : Filter Nat) ≤ atTop)
    (x : TraceQuotient τ htr (U : Filter Nat)) :
    finiteEquiv τ htr hτ U hU x = finiteEmbedding τ htr hτ U x := rfl

theorem finiteEquiv_trace (hU : (U : Filter Nat) ≤ atTop)
    (x : TraceQuotient τ htr (U : Filter Nat)) :
    finiteTrace τ htr hτ U (finiteEquiv τ htr hτ U hU x) = ultratrace τ htr hτ U x :=
  finiteTrace_embedding τ htr hτ U x

theorem wOTEmbedding_surjective (hU : (U : Filter Nat) ≤ atTop) :
    Function.Surjective (wOTEmbedding τ htr hτ U) := by
  intro T
  obtain ⟨x, hx⟩ := finiteEmbedding_surjective τ htr hτ U hU ((operatorClosureEquiv τ htr hτ U).symm T)
  refine ⟨x, ?_⟩
  have he := congrArg (operatorClosureEquiv τ htr hτ U) hx
  rw [(operatorClosureEquiv τ htr hτ U).apply_symm_apply] at he
  exact he

noncomputable def wOTEquiv (hU : (U : Filter Nat) ≤ atTop) :
    TraceQuotient τ htr (U : Filter Nat) ≃⋆ₐ[ℂ] WOTClosure τ htr hτ U :=
  StarAlgEquiv.ofBijective (wOTEmbedding τ htr hτ U)
    ⟨wOTEmbedding_injective τ htr hτ U, wOTEmbedding_surjective τ htr hτ U hU⟩

@[simp] theorem wOTEquiv_apply (hU : (U : Filter Nat) ≤ atTop)
    (x : TraceQuotient τ htr (U : Filter Nat)) :
    wOTEquiv τ htr hτ U hU x = wOTEmbedding τ htr hτ U x := rfl

theorem wOTEquiv_trace (hU : (U : Filter Nat) ≤ atTop)
    (x : TraceQuotient τ htr (U : Filter Nat)) :
    wOTTrace τ htr hτ U (wOTEquiv τ htr hτ U hU x) = ultratrace τ htr hτ U x :=
  wOTTrace_embedding τ htr hτ U x

theorem leftWOTRepresentation_range_eq (hU : (U : Filter Nat) ≤ atTop) :
    (leftWOTRepresentation τ htr hτ U).range = wOTAlgebra τ htr hτ U := by
  ext T
  constructor
  · rintro ⟨x, rfl⟩
    exact leftWOTRepresentation_mem τ htr hτ U x
  · intro hT
    obtain ⟨x, hx⟩ := wOTEmbedding_surjective τ htr hτ U hU ⟨T, hT⟩
    exact ⟨x, congrArg (fun S : WOTClosure τ htr hτ U => S.val) hx⟩

theorem leftWOTRepresentation_range_isClosed (hU : (U : Filter Nat) ≤ atTop) :
    IsClosed ((leftWOTRepresentation τ htr hτ U).range :
      Set (TraceHilbert τ htr hτ U →WOT[ℂ] TraceHilbert τ htr hτ U)) := by
  rw [leftWOTRepresentation_range_eq τ htr hτ U hU]
  exact wOTAlgebra_isClosed τ htr hτ U


end NatIdentification

end SynchronousBinary.TracialUltrapower
