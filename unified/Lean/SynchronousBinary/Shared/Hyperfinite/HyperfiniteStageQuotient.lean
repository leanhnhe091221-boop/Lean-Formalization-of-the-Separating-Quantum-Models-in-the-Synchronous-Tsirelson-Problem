import SynchronousBinary.Shared.Hyperfinite.HyperfiniteProjectionRepresentatives
import SynchronousBinary.Matrix.Ultraproducts.MatrixQuotientScalarCenter

/-! Concrete hyperfinite ultrapower construction and matrix representatives. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace SynchronousBinary.Hyperfinite
open Filter
open SynchronousBinary.MatrixAnalysis
open scoped Topology ComplexOrder
open scoped MatrixOrder Matrix.Norms.L2Operator

def stageQuotientMap (s : ℕ → ℕ) :
    MatrixTracialQuotient (fun k => HyperfiniteConstruction.dims (s k)) (hyperfilter ℕ : Filter ℕ)
      →⋆ₐ[ℂ] Ultrapower where
  __ := Ideal.Quotient.liftₐ (matrixNullIdeal (fun k => HyperfiniteConstruction.dims (s k))
    (hyperfilter ℕ : Filter ℕ))
    ((TracialUltrapower.quotientStarAlgHom trace trace_cyclic (hyperfilter ℕ : Filter ℕ)).comp
      (stageSequenceMap s)).toAlgHom (by
        intro A hA
        change Tendsto (fun k => hsNorm (A.val k)) (hyperfilter ℕ : Filter ℕ) (𝓝 0) at hA
        apply (TracialUltrapower.quotientMk_eq_zero_iff trace trace_cyclic
          (hyperfilter ℕ : Filter ℕ) _).mpr
        change Tendsto (fun k => ‖trace.toPreGNS (coordinateMap (s k) (A.val k))‖) _ _
        simpa only [← vectorMap_norm_preGNS,coordinateMap_vector_norm] using hA)
  map_star' x := by
    refine Quotient.inductionOn x (fun A => ?_)
    change TracialUltrapower.quotientMk trace trace_cyclic (hyperfilter ℕ : Filter ℕ)
      (stageSequenceMap s (star A))=_
    exact map_star ((TracialUltrapower.quotientStarAlgHom trace trace_cyclic
      (hyperfilter ℕ : Filter ℕ)).comp (stageSequenceMap s)) A


@[simp] theorem stageQuotientMap_mk (s : ℕ → ℕ)
    (A : BoundedMatrixSequence (fun k => HyperfiniteConstruction.dims (s k))) :
    stageQuotientMap s (matrixQuotientMk _ (hyperfilter ℕ : Filter ℕ) A)=
      TracialUltrapower.quotientMk trace trace_cyclic (hyperfilter ℕ : Filter ℕ) (stageSequenceMap s A) := rfl

theorem stageQuotientMap_injective (s : ℕ → ℕ) : Function.Injective (stageQuotientMap s) := by
  intro x y h
  obtain ⟨A,rfl⟩ := matrixQuotientMk_surjective _ _ x
  obtain ⟨B,rfl⟩ := matrixQuotientMk_surjective _ _ y
  apply (matrixQuotientMk_eq_iff _ (hyperfilter ℕ : Filter ℕ) A B).mpr
  have ht := (TracialUltrapower.quotientMk_eq_iff trace trace_cyclic
    (hyperfilter ℕ : Filter ℕ) _ _).mp h
  change Tendsto (fun k => ‖trace.toPreGNS
    (coordinateMap (s k) (A.val k)-coordinateMap (s k) (B.val k))‖) _ _ at ht
  simpa only [← map_sub,← vectorMap_norm_preGNS,coordinateMap_vector_norm] using ht

theorem stageQuotientMap_trace (s : ℕ → ℕ)
    (x : MatrixTracialQuotient (fun k => HyperfiniteConstruction.dims (s k)) (hyperfilter ℕ : Filter ℕ)) :
    ultrapowerTrace (stageQuotientMap s x)=matrixUltratrace _
      (fun k => HyperfiniteConstruction.dims_pos (s k)) (hyperfilter ℕ) x := by
  obtain ⟨A,rfl⟩ := matrixQuotientMk_surjective _ _ x
  change TracialUltrapower.sequenceUltratrace trace (hyperfilter ℕ) (stageSequenceMap s A)=_
  apply tendsto_nhds_unique (TracialUltrapower.sequenceUltratrace_tendsto trace trace_one
    (hyperfilter ℕ) (stageSequenceMap s A))
  change Tendsto (fun k => trace (coordinateMap (s k) (A.val k))) _ _
  simp only [coordinateMap_trace]
  exact matrixSequenceUltratrace_tendsto _ (fun k => HyperfiniteConstruction.dims_pos (s k)) (hyperfilter ℕ) A

theorem expectation_norm_le_four (n : ℕ) (x : R.toStarSubalgebra) :
    ‖expectation n x‖≤4*‖x‖ := by
  obtain ⟨y,hy,hyn,he⟩ := CStarAlgebra.exists_sum_four_nonneg x
  conv_lhs => rw [he]
  simp only [map_sum,map_smul]
  apply (norm_sum_le _ _).trans
  simp only [norm_smul,norm_pow,Complex.norm_I,one_pow,one_mul]
  apply (Finset.sum_le_sum (g := fun _ => ‖x‖) (fun i _ => ?_)).trans (by simp [mul_comm])
  exact (expectation_nonneg_norm n (y i) (hy i)).trans (hyn i)


theorem sequence_stage_approximation {ι : Type*} [Fintype ι]
    (B : ι → TracialUltrapower.BoundedSequence ℕ R.toStarSubalgebra) :
    ∃ (s : ℕ → ℕ) (A : ι → BoundedMatrixSequence (fun k => HyperfiniteConstruction.dims (s k))),
      ∀ i, TracialUltrapower.quotientMk trace trace_cyclic (hyperfilter ℕ : Filter ℕ)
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
      refine ⟨4*C,by positivity,fun k => ?_⟩
      rw [HyperfiniteConstruction.coordinates_norm,← NonUnitalStarAlgHom.norm_map (stageMap (s k))
        (stageMap_injective (s k))]
      exact (expectation_norm_le_four (s k) ((B i).val k)).trans
        (mul_le_mul_of_nonneg_left (hbound k) (by norm_num))⟩
  refine ⟨s,A,fun i => ?_⟩
  apply (TracialUltrapower.quotientMk_eq_iff trace trace_cyclic (hyperfilter ℕ : Filter ℕ) _ _).mpr
  have he (k : ℕ) : (stageSequenceMap s (A i)).val k=expectation (s k) ((B i).val k) := by
    change stageMap (s k) ((HyperfiniteConstruction.coordinates (s k)).symm
      (HyperfiniteConstruction.coordinates (s k) _))=_
    rw [(HyperfiniteConstruction.coordinates (s k)).symm_apply_apply];rfl
  simp only [he,← vectorMap_norm_preGNS]
  exact (squeeze_zero (fun k => norm_nonneg _) (fun k => (hs k i).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mono_left Nat.hyperfilter_le_atTop

theorem exists_stageQuotient_preimage (x : Ultrapower) :
    ∃ (s : ℕ → ℕ)
      (y : MatrixTracialQuotient (fun k => HyperfiniteConstruction.dims (s k)) (hyperfilter ℕ : Filter ℕ)),
      stageQuotientMap s y=x := by
  obtain ⟨B,rfl⟩ := TracialUltrapower.quotientMk_surjective trace trace_cyclic
    (hyperfilter ℕ : Filter ℕ) x
  obtain ⟨s,A,hA⟩ := sequence_stage_approximation (fun _ : Unit => B)
  exact ⟨s,matrixQuotientMk _ _ (A ()),hA ()⟩

theorem ultrapower_center_scalar (x : Ultrapower) (hx : ∀ y, Commute x y) :
    x=ultrapowerTrace x • 1 := by
  obtain ⟨s,y,hy⟩ := exists_stageQuotient_preimage x
  have hc (z) : Commute y z := by
    apply (stageQuotientMap_injective s)
    change stageQuotientMap s (y*z)=stageQuotientMap s (z*y)
    rw [map_mul,map_mul,hy]
    exact (hx (stageQuotientMap s z)).eq
  have he := matrixQuotient_center_scalar _
    (fun k => HyperfiniteConstruction.dims_pos (s k)) (hyperfilter ℕ) y hc
  calc
    x=stageQuotientMap s y := hy.symm
    _=matrixUltratrace _ (fun k => HyperfiniteConstruction.dims_pos (s k)) (hyperfilter ℕ) y • 1 := by
      simpa only [map_smul,map_one] using congrArg (stageQuotientMap s) he
    _=ultrapowerTrace x • 1 := by rw [← stageQuotientMap_trace,hy]

end SynchronousBinary.Hyperfinite
