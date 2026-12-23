import SynchronousBinary.Shared.Hyperfinite.HyperfiniteProjectionApproximation

/-! Actual bounded matrix-stage representatives of finite positive R-sequence families. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Hyperfinite
open MatrixAnalysis
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator

open Filter

theorem expectation_nonneg_norm (n : ℕ) (x : R.toStarSubalgebra) (hx : 0≤x) :
    ‖expectation n x‖≤‖x‖ := by
  have h := (expectationPositive n).norm_apply_le_of_nonneg x hx
  change ‖expectation n x‖≤‖expectation n 1‖*‖x‖ at h
  simpa only [expectation_one,norm_one,one_mul] using h

def coordinateMap (n : ℕ) : CMatrix (HyperfiniteConstruction.dims n) →⋆ₐ[ℂ] R.toStarSubalgebra :=
  (stageMap n).comp (HyperfiniteConstruction.coordinates n).symm.toStarAlgHom

theorem coordinateMap_norm (n : ℕ) (a : CMatrix (HyperfiniteConstruction.dims n)) :
    ‖coordinateMap n a‖=matrixOpNorm a := by
  exact NonUnitalStarAlgHom.norm_map (coordinateMap n) ((stageMap_injective n).comp
    (HyperfiniteConstruction.coordinates n).symm.injective) a

theorem coordinateMap_trace (n : ℕ) (a : CMatrix (HyperfiniteConstruction.dims n)) :
    trace (coordinateMap n a)=normalizedTrace a := by
  rw [coordinateMap,StarAlgHom.comp_apply,stageMap_trace]
  exact (HyperfiniteConstruction.coordinates_trace n _).symm.trans
    (congrArg normalizedTrace ((HyperfiniteConstruction.coordinates n).apply_symm_apply a))

theorem coordinateMap_vector_norm (n : ℕ) (a : CMatrix (HyperfiniteConstruction.dims n)) :
    ‖vectorMap (coordinateMap n a)‖=hsNorm a := by
  rw [coordinateMap,StarAlgHom.comp_apply,vector_stage_norm]
  exact congrArg hsNorm ((HyperfiniteConstruction.coordinates n).apply_symm_apply a)

def stageSequenceMap (s : ℕ → ℕ) :
    BoundedMatrixSequence (fun k => HyperfiniteConstruction.dims (s k)) →⋆ₐ[ℂ]
      TracialUltrapower.BoundedSequence ℕ R.toStarSubalgebra where
  toFun a := ⟨fun k => coordinateMap (s k) (a.val k),by
    obtain ⟨C,hC,ha⟩ := BoundedMatrixSequence.bound _ a
    exact ⟨C,hC,fun k => (coordinateMap_norm _ _).le.trans (ha k)⟩⟩
  map_one' := by apply Subtype.ext; funext k; exact map_one _
  map_zero' := by apply Subtype.ext; funext k; exact map_zero _
  map_add' a b := by apply Subtype.ext; funext k; exact map_add _ _ _
  map_mul' a b := by apply Subtype.ext; funext k; exact map_mul _ _ _
  commutes' c := by apply Subtype.ext; funext k; exact (coordinateMap (s k)).commutes c
  map_star' a := by apply Subtype.ext; funext k; exact map_star _ _

theorem positive_sequence_stage_approximation {ι : Type*} [Fintype ι]
    (B : ι → TracialUltrapower.BoundedSequence ℕ R.toStarSubalgebra)
    (hB : ∀ i k, 0≤(B i).val k) :
    ∃ (s : ℕ → ℕ) (A : ι → BoundedMatrixSequence (fun k => HyperfiniteConstruction.dims (s k))),
      (∀ i k, 0≤(A i).val k) ∧ ∀ i,
      TracialUltrapower.quotientMk trace trace_cyclic (hyperfilter ℕ : Filter ℕ)
        (stageSequenceMap s (A i)) =
      TracialUltrapower.quotientMk trace trace_cyclic (hyperfilter ℕ : Filter ℕ) (B i) := by
  classical
  have hex (k : ℕ) : ∃ n, ∀ i,
      ‖vectorMap (expectation n ((B i).val k)-(B i).val k)‖<1/((k:ℝ)+1) := by
    have he (i : ι) : ∀ᶠ n in atTop,
        ‖vectorMap (expectation n ((B i).val k)-(B i).val k)‖<1/((k:ℝ)+1) := by
      simpa only [dist_eq_norm,map_sub] using (expectation_vector_tendsto ((B i).val k)).eventually
        (Metric.ball_mem_nhds (vectorMap ((B i).val k)) (by positivity : 0<1/((k:ℝ)+1)))
    exact (Filter.eventually_all.mpr he).exists
  choose s hs using hex
  let A (i : ι) : BoundedMatrixSequence (fun k => HyperfiniteConstruction.dims (s k)) :=
    ⟨fun k => HyperfiniteConstruction.coordinates (s k) (expectationMatrix (s k) ((B i).val k)),by
      obtain ⟨C,hC,hbound⟩ := TracialUltrapower.BoundedSequence.bound (B i)
      refine ⟨C,hC,fun k => ?_⟩
      rw [HyperfiniteConstruction.coordinates_norm,← NonUnitalStarAlgHom.norm_map (stageMap (s k))
        (stageMap_injective (s k))]
      exact (expectation_nonneg_norm (s k) ((B i).val k) (hB i k)).trans (hbound k)⟩
  refine ⟨s,A,fun i k => ?_,fun i => ?_⟩
  · exact map_nonneg (HyperfiniteConstruction.coordinates (s k)).toStarAlgHom
      (expectationMatrix_nonneg (s k) ((B i).val k) (hB i k))
  · apply (TracialUltrapower.quotientMk_eq_iff trace trace_cyclic (hyperfilter ℕ : Filter ℕ) _ _).mpr
    have he (k : ℕ) : (stageSequenceMap s (A i)).val k=expectation (s k) ((B i).val k) := by
      change stageMap (s k) ((HyperfiniteConstruction.coordinates (s k)).symm
        (HyperfiniteConstruction.coordinates (s k) _))=_
      rw [(HyperfiniteConstruction.coordinates (s k)).symm_apply_apply];rfl
    simp only [he,← vectorMap_norm_preGNS]
    apply (squeeze_zero (fun k => norm_nonneg _) (fun k => (hs k i).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mono_left Nat.hyperfilter_le_atTop



end SynchronousBinary.Hyperfinite
