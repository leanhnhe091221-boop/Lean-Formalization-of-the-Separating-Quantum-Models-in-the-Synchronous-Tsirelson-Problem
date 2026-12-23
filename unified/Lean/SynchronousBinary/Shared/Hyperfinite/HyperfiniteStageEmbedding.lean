import SynchronousBinary.Shared.Hyperfinite.HyperfiniteMatrixStages

/-! Compatible trace-preserving embeddings of the factorial matrix stages into one actual matrix tracial quotient. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.HyperfiniteConstruction
open Matrix MatrixAnalysis Filter
open scoped Topology ComplexOrder Kronecker Matrix.Norms.L2Operator
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
include hU

theorem quotient_sequence_one (n : ℕ) :
    matrixQuotientMk dims (U : Filter ℕ) (stageSequence n 1)=1 := by
  rw [← map_one (matrixQuotientMk dims (U : Filter ℕ))]
  apply (matrixQuotientMk_eq_iff dims (U : Filter ℕ) _ _).mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [hU (eventually_ge_atTop n)] with k hk
  simp [stageSequence,hk]

def stageEmbedding (n : ℕ) : StageMatrix n →⋆ₐ[ℂ] MatrixTracialQuotient dims (U : Filter ℕ) where
  toFun a := matrixQuotientMk dims (U : Filter ℕ) (sequenceHom n a)
  map_zero' := by rw [map_zero,map_zero]
  map_add' a b := by rw [map_add,map_add]
  map_mul' a b := by rw [map_mul,map_mul]
  map_one' := quotient_sequence_one U hU n
  commutes' z := by
    change matrixQuotientMk dims (U : Filter ℕ) (sequenceHom n (algebraMap ℂ (StageMatrix n) z))= _
    rw [Algebra.algebraMap_eq_smul_one,map_smul]
    change (matrixQuotientStarAlgHom dims (U : Filter ℕ)) (z • sequenceHom n 1)= _
    rw [map_smul]
    change z • matrixQuotientMk dims (U : Filter ℕ) (stageSequence n 1)= _
    rw [quotient_sequence_one U hU n,Algebra.algebraMap_eq_smul_one]
  map_star' a := by
    change matrixQuotientMk dims (U : Filter ℕ) (sequenceHom n (star a))= _
    rw [map_star,← matrixQuotientMk_star]

theorem stageEmbedding_trace (n : ℕ) (a : StageMatrix n) :
    matrixUltratrace dims dims_pos U (stageEmbedding U hU n a)=stageTrace a := by
  change matrixSequenceUltratrace dims U (stageSequence n a)=stageTrace a
  apply tendsto_nhds_unique (matrixSequenceUltratrace_tendsto dims dims_pos U _)
  apply tendsto_const_nhds.congr'
  filter_upwards [hU (eventually_ge_atTop n)] with k hk
  simp only [stageSequence,dif_pos hk,coordinates_trace,embed_trace]

theorem stageEmbedding_compatible {n m : ℕ} (h : n ≤ m) (a : StageMatrix n) :
    stageEmbedding U hU n a=stageEmbedding U hU m (embed h a) := by
  apply (matrixQuotientMk_eq_iff dims (U : Filter ℕ) _ _).mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [hU (eventually_ge_atTop m)] with k hk
  have he := congrArg (fun f : StageMatrix n →⋆ₐ[ℂ] StageMatrix k => f a) (embed_trans h hk)
  simp only [StarAlgHom.comp_apply] at he
  change 0=hsNorm ((stageSequence n a).val k-(stageSequence m (embed h a)).val k)
  simp only [stageSequence,dif_pos hk,dif_pos (h.trans hk),he,sub_self,hsNorm_zero]

omit hU in
theorem stageTrace_faithful {n : ℕ} (a : StageMatrix n) (ha : stageTrace (star a*a)=0) : a=0 := by
  have hc : (Fintype.card (Stage n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht : Matrix.trace (star a*a)=0 := (div_eq_zero_iff.mp ha).resolve_right hc
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ht

theorem stageEmbedding_injective (n : ℕ) : Function.Injective (stageEmbedding U hU n) := by
  intro a b hab
  apply sub_eq_zero.mp
  apply stageTrace_faithful (a-b)
  have hz : stageEmbedding U hU n (a-b)=0 := by rw [map_sub,hab,sub_self]
  have ht := stageEmbedding_trace U hU n (star (a-b)*(a-b))
  rw [map_mul,map_star,hz,star_zero,mul_zero,matrixUltratrace_zero] at ht
  exact ht.symm


end SynchronousBinary.HyperfiniteConstruction
