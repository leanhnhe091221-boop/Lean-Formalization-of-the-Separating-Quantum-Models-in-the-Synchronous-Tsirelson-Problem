import SynchronousBinary.Shared.Hyperfinite.HyperfiniteSequenceApproximation
import SynchronousBinary.Matrix.Projections.MatrixProjectionSequence

/-! Simultaneous matrix projection lifts in the actual bounded-R-sequence quotient. -/
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Hyperfinite
open MatrixAnalysis
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
open Filter

theorem ultrapower_projection_matrix_representatives {ι : Type*} [Fintype ι]
    (x : ι → Ultrapower) (hx : ∀ i, IsStarProjection (x i)) :
    ∃ (s : ℕ → ℕ) (P : ι → BoundedMatrixSequence (fun k => HyperfiniteConstruction.dims (s k))),
      (∀ i k, IsStarProjection ((P i).val k)) ∧ ∀ i,
      TracialUltrapower.quotientMk trace trace_cyclic (hyperfilter ℕ : Filter ℕ)
        (stageSequenceMap s (P i))=x i := by
  classical
  let F := TracialUltrapower.quotientMk trace trace_cyclic (hyperfilter ℕ : Filter ℕ)
  choose B hB using fun i => TracialUltrapower.quotientMk_surjective trace trace_cyclic
    (hyperfilter ℕ : Filter ℕ) (x i)
  let C (i : ι) := star (B i)*B i
  have hC (i : ι) : F (C i)=x i := by
    change F (star (B i)*B i)=x i
    rw [map_mul,← TracialUltrapower.quotientMk_star,hB,(hx i).isSelfAdjoint.star_eq,
      (hx i).isIdempotentElem.eq]
  obtain ⟨s,A,hA,hAC⟩ := positive_sequence_stage_approximation C
    (fun i k => star_mul_self_nonneg ((B i).val k))
  let d (k : ℕ) := HyperfiniteConstruction.dims (s k)
  let T := stageSequenceMap s
  have hAx (i : ι) : F (T (A i))=x i := (hAC i).trans (hC i)
  let P (i : ι) := boundedProjectionSequence d (fun k => matrixHalfProjection ((A i).val k))
    (fun k => matrixHalfProjection_isStarProjection _)
  refine ⟨s,P,fun i k => matrixHalfProjection_isStarProjection _,fun i => ?_⟩
  have hz : F (T (A i*A i-A i))=0 := by
    rw [map_sub T,map_mul T,map_sub F,map_mul F,hAx,(hx i).isIdempotentElem.eq,sub_self]
  have ht := (TracialUltrapower.quotientMk_eq_zero_iff trace trace_cyclic
    (hyperfilter ℕ : Filter ℕ) _).mp hz
  change Tendsto (fun k => ‖trace.toPreGNS (coordinateMap (s k)
    ((A i).val k*(A i).val k-(A i).val k))‖) _ _ at ht
  have hdefect : Tendsto (fun k => 2*hsNorm ((A i).val k*(A i).val k-(A i).val k))
      (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
    simpa only [← vectorMap_norm_preGNS,coordinateMap_vector_norm,mul_zero] using ht.const_mul 2
  have herr : Tendsto (fun k => hsNorm ((P i).val k-(A i).val k))
      (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
    apply squeeze_zero (fun k => hsNorm_nonneg _) (fun k => ?_) hdefect
    exact positive_matrix_projection_rounding (d k) (hA i k)
  have he : F (T (P i))=F (T (A i)) := by
    apply (TracialUltrapower.quotientMk_eq_iff trace trace_cyclic
      (hyperfilter ℕ : Filter ℕ) _ _).mpr
    change Tendsto (fun k => ‖trace.toPreGNS
      (coordinateMap (s k) ((P i).val k)-coordinateMap (s k) ((A i).val k))‖) _ _
    simpa only [← map_sub,← vectorMap_norm_preGNS,coordinateMap_vector_norm] using herr
  exact he.trans (hAx i)

theorem ultrapower_projection_moments_approximable {ι : Type*} [Fintype ι]
    (x : ι → Ultrapower) (hx : ∀ i, IsStarProjection (x i)) :
    MatrixApproximable (fun i j => (ultrapowerTrace (x i*x j)).re) := by
  classical
  obtain ⟨s,P,hP,hquot⟩ := ultrapower_projection_matrix_representatives x hx
  let T := stageSequenceMap s
  let F := TracialUltrapower.quotientMk trace trace_cyclic (hyperfilter ℕ : Filter ℕ)
  intro ε hε
  have hev (i j : ι) : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ),
      |(ultrapowerTrace (x i*x j)).re-
        (normalizedTrace ((P i).val k*(P j).val k)).re|<ε := by
    have htrace : TracialUltrapower.sequenceUltratrace trace (hyperfilter ℕ)
        (T (P i*P j))=ultrapowerTrace (x i*x j) := by
      change ultrapowerTrace (F (T (P i*P j)))=_
      rw [map_mul T,map_mul F,hquot,hquot]
    have ht := Complex.continuous_re.continuousAt.tendsto.comp
      (TracialUltrapower.sequenceUltratrace_tendsto trace trace_one (hyperfilter ℕ) (T (P i*P j)))
    rw [htrace] at ht
    change Tendsto (fun k => (trace (coordinateMap (s k) ((P i).val k*(P j).val k))).re)
      (hyperfilter ℕ : Filter ℕ) (𝓝 (ultrapowerTrace (x i*x j)).re) at ht
    simp only [coordinateMap_trace] at ht
    simpa only [Function.comp_def,Real.dist_eq,abs_sub_comm] using (Metric.tendsto_nhds.mp ht) ε hε
  obtain ⟨k,hk⟩ := (Filter.eventually_all.mpr
    (fun i => Filter.eventually_all.mpr (hev i))).exists
  let Q (i : ι) := (P i).val k
  refine ⟨matrixMoments Q,⟨HyperfiniteConstruction.dims (s k),HyperfiniteConstruction.dims_pos _,Q,?_,rfl⟩,?_⟩
  · intro i
    exact ⟨(hP i k).isIdempotentElem.eq,(hP i k).isSelfAdjoint.star_eq⟩
  · intro i j
    simpa only [normalizedTrace,Complex.div_natCast_re,matrixMoments,Q] using hk i j

end SynchronousBinary.Hyperfinite
