import SynchronousBinary.Shared.Hyperfinite.HyperfiniteConditionalExpectation
import SynchronousBinary.Shared.Analysis.PositiveMatrixRounding

/-! Simultaneous projection approximation by a single full-matrix stage. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Hyperfinite
open MatrixAnalysis
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
theorem vectorMap_norm_preGNS (a : R.toStarSubalgebra) : ‖vectorMap a‖=‖trace.toPreGNS a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := congrArg Complex.re (trace.preGNS_norm_sq (trace.toPreGNS a))
  change (↑‖trace.toPreGNS a‖ ^ 2 : ℂ).re=(trace (star a*a)).re at h
  rw [← vectorMap_inner] at h
  calc
    ‖vectorMap a‖^2=(inner ℂ (vectorMap a) (vectorMap a)).re :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    _=‖trace.toPreGNS a‖^2 := by
      simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using h.symm


theorem vectorMap_mul_left (a b : R.toStarSubalgebra) :
    ‖vectorMap (a*b)‖≤‖a‖*‖vectorMap b‖ := by
  rw [vectorMap_norm_preGNS,vectorMap_norm_preGNS]
  exact TracialUltrapower.traceTwoNorm_mul_left trace a b

theorem vectorMap_mul_right (a b : R.toStarSubalgebra) :
    ‖vectorMap (a*b)‖≤‖b‖*‖vectorMap a‖ := by
  rw [vectorMap_norm_preGNS,vectorMap_norm_preGNS]
  exact TracialGNS.preGNS_norm_mul_right trace trace_cyclic b a

theorem vector_stage_norm (n : ℕ) (a : HyperfiniteConstruction.StageMatrix n) :
    ‖vectorMap (stageMap n a)‖=hsNorm (HyperfiniteConstruction.coordinates n a) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (hsNorm_nonneg _)).mp
  calc
    ‖vectorMap (stageMap n a)‖^2=(trace (star (stageMap n a)*stageMap n a)).re := by
      rw [← vectorMap_inner]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    _=(HyperfiniteConstruction.stageTrace (star a*a)).re := by
      rw [← map_star (stageMap n),← map_mul (stageMap n),stageMap_trace]
    _=(normalizedTrace (star (HyperfiniteConstruction.coordinates n a)*
        HyperfiniteConstruction.coordinates n a)).re := by
      rw [← map_star (HyperfiniteConstruction.coordinates n),← map_mul (HyperfiniteConstruction.coordinates n),
        HyperfiniteConstruction.coordinates_trace]
    _=hsNorm (HyperfiniteConstruction.coordinates n a)^2 := by
      rw [normalizedTrace_gram,Complex.ofReal_re]

instance algebra_nontrivial : Nontrivial R.toStarSubalgebra := by
  apply nontrivial_of_ne (1 : R.toStarSubalgebra) 0
  intro h
  have ht := congrArg trace h
  rw [trace_one,map_zero] at ht
  exact one_ne_zero ht

theorem expectation_norm_le_one (n : ℕ) (x : R.toStarSubalgebra) (hx : 0≤x) (hx1 : x≤1) :
    ‖expectation n x‖≤1 := by
  have h := CStarAlgebra.norm_le_norm_of_nonneg_of_le (expectation_nonneg n x hx)
    (expectation_le_one n x hx1)
  simpa only [norm_one] using h

theorem projection_defect_le (b P : R.toStarSubalgebra) (hP : IsStarProjection P) (hb : ‖b‖≤1) :
    ‖vectorMap (b*b-b)‖≤3*‖vectorMap (b-P)‖ := by
  have he : b*b-b=b*(b-P)+(b-P)*P-(b-P) := by
    rw [mul_sub,sub_mul,hP.isIdempotentElem.eq]
    abel
  rw [he,map_sub,map_add]
  have h := (norm_sub_le (vectorMap (b*(b-P))+vectorMap ((b-P)*P)) (vectorMap (b-P))).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  have hl := vectorMap_mul_left b (b-P)
  have hr := vectorMap_mul_right (b-P) P
  have hbl := mul_le_mul_of_nonneg_right hb (norm_nonneg (vectorMap (b-P)))
  have hpr := mul_le_mul_of_nonneg_right hP.norm_le (norm_nonneg (vectorMap (b-P)))
  nlinarith

def roundedStageMatrix (n : ℕ) (x : R.toStarSubalgebra) : HyperfiniteConstruction.StageMatrix n :=
  (HyperfiniteConstruction.coordinates n).symm
    (matrixHalfProjection (HyperfiniteConstruction.coordinates n (expectationMatrix n x)))

theorem roundedStageMatrix_projection (n : ℕ) (x : R.toStarSubalgebra) :
    IsStarProjection (roundedStageMatrix n x) :=
  (matrixHalfProjection_isStarProjection _).map (HyperfiniteConstruction.coordinates n).symm.toStarAlgHom

theorem roundedStageMatrix_error (n : ℕ) (P : R.toStarSubalgebra) (hP : IsStarProjection P) :
    ‖vectorMap (stageMap n (roundedStageMatrix n P)-P)‖≤
      7*‖vectorMap (expectation n P-P)‖ := by
  let a := expectationMatrix n P
  let C := HyperfiniteConstruction.coordinates n
  have hCa : 0≤C a := by
    apply injective_starHom_nonneg C.symm.toStarAlgHom C.symm.injective
    change 0 ≤ C.symm (C a)
    rw [C.symm_apply_apply]
    exact expectationMatrix_nonneg n P hP.nonneg
  have hround := positive_matrix_projection_rounding (HyperfiniteConstruction.dims n) hCa
  have hround' : ‖vectorMap (stageMap n (roundedStageMatrix n P-a))‖≤
      2*‖vectorMap (expectation n P*expectation n P-expectation n P)‖ := by
    rw [vector_stage_norm]
    change hsNorm (C (C.symm (matrixHalfProjection (C a))-a))≤_
    rw [map_sub,C.apply_symm_apply]
    have he : expectation n P*expectation n P-expectation n P=stageMap n (a*a-a) := by
      rw [map_sub,map_mul];rfl
    rw [he,vector_stage_norm]
    simpa only [map_sub,map_mul,rectHSNorm,hsNorm] using hround
  have hd := projection_defect_le (expectation n P) P hP
    (expectation_norm_le_one n P hP.nonneg hP.le_one)
  have he : stageMap n (roundedStageMatrix n P)-P=
      stageMap n (roundedStageMatrix n P-a)+(expectation n P-P) := by
    rw [map_sub]
    change stageMap n (roundedStageMatrix n P)-P=
      stageMap n (roundedStageMatrix n P)-stageMap n a+(stageMap n a-P)
    abel
  rw [he,map_add]
  exact (norm_add_le _ _).trans (by linarith)

theorem finite_projection_approximation {ι : Type*} [Fintype ι]
    (P : ι → R.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i)) (ε : ℝ) (hε : 0<ε) :
    ∃ (n : ℕ) (Q : ι → HyperfiniteConstruction.StageMatrix n),
      (∀ i, IsStarProjection (Q i)) ∧ ∀ i, ‖vectorMap (stageMap n (Q i)-P i)‖<ε := by
  have he (i : ι) : ∀ᶠ n in Filter.atTop, ‖vectorMap (expectation n (P i)-P i)‖<ε/8 := by
    simpa only [dist_eq_norm,map_sub] using (expectation_vector_tendsto (P i)).eventually
      (Metric.ball_mem_nhds (vectorMap (P i)) (by positivity : 0<ε/8))
  obtain ⟨n,hn⟩ := (Filter.eventually_all.mpr he).exists
  refine ⟨n,fun i => roundedStageMatrix n (P i),fun i => roundedStageMatrix_projection n (P i),?_⟩
  intro i
  have h := roundedStageMatrix_error n (P i) (hP i)
  have hi := hn i
  linarith

end SynchronousBinary.Hyperfinite
