import SynchronousBinary.Shared.Hyperfinite.HyperfiniteNormalDefinitions

/-! Concrete hyperfinite ultrapower construction and matrix representatives. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace SynchronousBinary.Hyperfinite
open Filter
open SynchronousBinary.MatrixAnalysis
open scoped Topology ComplexOrder
open scoped MatrixOrder Matrix.Norms.L2Operator

theorem positive_contraction_sequence_stage_approximation {ι : Type*} [Fintype ι]
    (B : ι → TracialUltrapower.BoundedSequence ℕ R.toStarSubalgebra)
    (hB : ∀ i k, 0≤(B i).val k ∧ (B i).val k≤1) :
    ∃ (s : ℕ → ℕ) (A : ι → BoundedMatrixSequence (fun k => HyperfiniteConstruction.dims (s k))),
      (∀ i k, 0≤(A i).val k ∧ (A i).val k≤1) ∧ ∀ i,
      TracialUltrapower.quotientMk trace trace_cyclic (hyperfilter ℕ : Filter ℕ)
        (stageSequenceMap s (A i)) =
      TracialUltrapower.quotientMk trace trace_cyclic (hyperfilter ℕ : Filter ℕ) (B i) := by
  classical
  choose s Q hQ he using fun k : ℕ => finite_positive_contraction_approximation
    (fun i => (B i).val k) (fun i => hB i k) (1/((k:ℝ)+1)) (by positivity)
  let A (i : ι) : BoundedMatrixSequence (fun k => HyperfiniteConstruction.dims (s k)) :=
    ⟨fun k => HyperfiniteConstruction.coordinates (s k) (Q k i),by
      refine ⟨1,zero_le_one,fun k => ?_⟩
      rw [HyperfiniteConstruction.coordinates_norm]
      exact (CStarAlgebra.norm_le_norm_of_nonneg_of_le (hQ k i).1 (hQ k i).2).trans (by simp)⟩
  refine ⟨s,A,fun i k => ?_,fun i => ?_⟩
  · refine ⟨map_nonneg (HyperfiniteConstruction.coordinates (s k)).toStarAlgHom (hQ k i).1,?_⟩
    change HyperfiniteConstruction.coordinates (s k) (Q k i)≤1
    simpa only [map_one] using map_rel (HyperfiniteConstruction.coordinates (s k)) (hQ k i).2
  · apply (TracialUltrapower.quotientMk_eq_iff trace trace_cyclic (hyperfilter ℕ : Filter ℕ) _ _).mpr
    have hv (k : ℕ) : (stageSequenceMap s (A i)).val k=stageMap (s k) (Q k i) := by
      change stageMap (s k) ((HyperfiniteConstruction.coordinates (s k)).symm
        (HyperfiniteConstruction.coordinates (s k) _))=_
      rw [(HyperfiniteConstruction.coordinates (s k)).symm_apply_apply]
    simp only [hv,← vectorMap_norm_preGNS]
    exact (squeeze_zero (fun k => norm_nonneg _) (fun k => (he k i).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mono_left Nat.hyperfilter_le_atTop


theorem round_stage_sequence_mk_eq (s : ℕ → ℕ)
    (A P : BoundedMatrixSequence (fun k => HyperfiniteConstruction.dims (s k)))
    (hA : ∀ k, 0≤A.val k) (hP : ∀ k, P.val k=matrixHalfProjection (A.val k))
    (hq : IsStarProjection (TracialUltrapower.quotientMk trace trace_cyclic
      (hyperfilter ℕ : Filter ℕ) (stageSequenceMap s A))) :
    TracialUltrapower.quotientMk trace trace_cyclic (hyperfilter ℕ : Filter ℕ) (stageSequenceMap s P)=
      TracialUltrapower.quotientMk trace trace_cyclic (hyperfilter ℕ : Filter ℕ) (stageSequenceMap s A) := by
  let F := TracialUltrapower.quotientMk trace trace_cyclic (hyperfilter ℕ : Filter ℕ)
  let T := stageSequenceMap s
  have hz : F (T (A*A-A))=0 := by
    rw [map_sub T,map_mul T,map_sub F,map_mul F,hq.isIdempotentElem.eq,sub_self]
  have ht := (TracialUltrapower.quotientMk_eq_zero_iff trace trace_cyclic
    (hyperfilter ℕ : Filter ℕ) _).mp hz
  change Tendsto (fun k => ‖trace.toPreGNS (coordinateMap (s k)
    (A.val k*A.val k-A.val k))‖) _ _ at ht
  have hdefect : Tendsto (fun k => 2*hsNorm (A.val k*A.val k-A.val k))
      (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
    simpa only [← vectorMap_norm_preGNS,coordinateMap_vector_norm,mul_zero] using ht.const_mul 2
  have herr : Tendsto (fun k => hsNorm (P.val k-A.val k)) (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
    apply squeeze_zero (fun k => hsNorm_nonneg _) (fun k => ?_) hdefect
    rw [hP]
    exact positive_matrix_projection_rounding (HyperfiniteConstruction.dims (s k)) (hA k)
  apply (TracialUltrapower.quotientMk_eq_iff trace trace_cyclic (hyperfilter ℕ : Filter ℕ) _ _).mpr
  change Tendsto (fun k => ‖trace.toPreGNS
    (coordinateMap (s k) (P.val k)-coordinateMap (s k) (A.val k))‖) _ _
  simpa only [← map_sub,← vectorMap_norm_preGNS,coordinateMap_vector_norm] using herr

theorem normal_ultrapower_matrix_representatives {ι : Type*} [Fintype ι]
    (x : ι → ultrapowerAlgebra.toStarSubalgebra) (hx : ∀ i, 0≤x i ∧ x i≤1) :
    ∃ (s : ℕ → ℕ) (P : ι → BoundedMatrixSequence (fun k => HyperfiniteConstruction.dims (s k))),
      (∀ i k, 0≤(P i).val k ∧ (P i).val k≤1) ∧
      (∀ i, IsStarProjection (x i) → ∀ k, IsStarProjection ((P i).val k)) ∧
      ∀ i, ultrapowerEquiv (TracialUltrapower.quotientMk trace trace_cyclic
        (hyperfilter ℕ : Filter ℕ) (stageSequenceMap s (P i)))=x i := by
  classical
  let F := TracialUltrapower.quotientMk trace trace_cyclic (hyperfilter ℕ : Filter ℕ)
  choose B hB hBx using fun i => TracialUltrapower.finite_positive_contraction_lift
    trace trace_cyclic trace_one (hyperfilter ℕ) Nat.hyperfilter_le_atTop (x i) (hx i).1 (hx i).2
  obtain ⟨s,A,hA,hAB⟩ := positive_contraction_sequence_stage_approximation B hB
  let d (k : ℕ) := HyperfiniteConstruction.dims (s k)
  let T := stageSequenceMap s
  have hAx (i : ι) : ultrapowerEquiv (F (T (A i)))=x i := by
    exact (congrArg ultrapowerEquiv (hAB i)).trans (hBx i)
  let P (i : ι) : BoundedMatrixSequence d :=
    ⟨fun k => if IsStarProjection (x i) then matrixHalfProjection ((A i).val k) else (A i).val k,by
      refine ⟨1,zero_le_one,fun k => ?_⟩
      split_ifs
      · exact IsStarProjection.norm_le _ (matrixHalfProjection_isStarProjection _)
      · letI : NeZero (d k) := ⟨Nat.ne_of_gt (HyperfiniteConstruction.dims_pos (s k))⟩
        exact (CStarAlgebra.norm_le_norm_of_nonneg_of_le (hA i k).1 (hA i k).2).trans (by simp)⟩
  refine ⟨s,P,fun i k => ?_,fun i hi k => ?_,fun i => ?_⟩
  · change 0≤(if IsStarProjection (x i) then _ else _) ∧ (if IsStarProjection (x i) then _ else _)≤1
    split_ifs
    · exact ⟨(matrixHalfProjection_isStarProjection _).nonneg,(matrixHalfProjection_isStarProjection _).le_one⟩
    · exact hA i k
  · change IsStarProjection (if IsStarProjection (x i) then _ else _)
    rw [if_pos hi]
    exact matrixHalfProjection_isStarProjection _
  · by_cases hi : IsStarProjection (x i)
    · have hq : IsStarProjection (F (T (A i))) := by
        have h := hi.map ultrapowerEquiv.symm.toStarAlgHom
        change IsStarProjection (ultrapowerEquiv.symm (x i)) at h
        have he : ultrapowerEquiv.symm (x i)=F (T (A i)) :=
          (congrArg ultrapowerEquiv.symm (hAx i)).symm.trans (ultrapowerEquiv.symm_apply_apply _)
        exact he ▸ h
      have he : F (T (P i))=F (T (A i)) :=
        round_stage_sequence_mk_eq s (A i) (P i) (fun k => (hA i k).1)
          (fun k => if_pos hi) hq
      exact (congrArg ultrapowerEquiv he).trans (hAx i)
    · have he : P i=A i := by
        apply Subtype.ext;funext k
        exact if_neg hi
      exact (congrArg (fun z => ultrapowerEquiv (F (T z))) he).trans (hAx i)



open MatrixAnalysis Filter
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator

end SynchronousBinary.Hyperfinite
