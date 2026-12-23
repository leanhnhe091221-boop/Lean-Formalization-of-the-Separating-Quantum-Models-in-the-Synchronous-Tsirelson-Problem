import SynchronousBinary.Shared.Hyperfinite.HyperfiniteModel
import SynchronousBinary.Shared.Analysis.PositiveMatrixRounding
import SynchronousBinary.Shared.Analysis.TraceProjectionPositivity
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Actual trace-orthogonal expectations onto the finite full-matrix stages. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Hyperfinite
open MatrixAnalysis
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator

def vacuum : H := matrixHilbertEmbedding HyperfiniteConstruction.dims
  HyperfiniteConstruction.dims_pos (Filter.hyperfilter ℕ) 1

def vectorMap : R.toStarSubalgebra →ₗ[ℂ] H :=
  ((ContinuousLinearMap.apply ℂ H vacuum).toLinearMap).comp R.toStarSubalgebra.subtype.toLinearMap

theorem vectorMap_inner (a b : R.toStarSubalgebra) :
    inner ℂ (vectorMap a) (vectorMap b)=trace (star a*b) := by
  change inner ℂ (a.val vacuum) (b.val vacuum)=inner ℂ vacuum (a.val.adjoint (b.val vacuum))
  exact (a.val.adjoint_inner_right _ _).symm

theorem vectorMap_injective : Function.Injective vectorMap := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  apply trace_faithful a
  rw [← vectorMap_inner,ha,inner_zero_left]

def stageAlgebra (n : ℕ) : StarSubalgebra ℂ R.toStarSubalgebra := (stageMap n).range

def stageVector (n : ℕ) : HyperfiniteConstruction.StageMatrix n →ₗ[ℂ] H :=
  vectorMap.comp (stageMap n).toLinearMap

theorem stageVector_injective (n : ℕ) : Function.Injective (stageVector n) :=
  vectorMap_injective.comp (stageMap_injective n)

def stageSpace (n : ℕ) : Submodule ℂ H := (stageVector n).range

instance stageSpace_finite (n : ℕ) : FiniteDimensional ℂ (stageSpace n) := by
  unfold stageSpace
  infer_instance

instance stageSpace_projection (n : ℕ) : (stageSpace n).HasOrthogonalProjection := by
  infer_instance

instance stageAlgebra_finite (n : ℕ) : FiniteDimensional ℂ (stageAlgebra n) := by
  change FiniteDimensional ℂ (stageMap n).toLinearMap.range
  infer_instance

instance stageAlgebra_closed (n : ℕ) : IsClosed (stageAlgebra n : Set R.toStarSubalgebra) := by
  letI : FiniteDimensional ℂ (stageAlgebra n).toSubalgebra.toSubmodule := by
    change FiniteDimensional ℂ (stageMap n).toLinearMap.range
    infer_instance
  exact (stageAlgebra n).toSubalgebra.toSubmodule.closed_of_finiteDimensional

def expectationMatrix (n : ℕ) : R.toStarSubalgebra →ₗ[ℂ] HyperfiniteConstruction.StageMatrix n :=
  (LinearEquiv.ofInjective (stageVector n) (stageVector_injective n)).symm.toLinearMap.comp
    ((stageSpace n).orthogonalProjectionOnto.toLinearMap.comp vectorMap)

def expectation (n : ℕ) : R.toStarSubalgebra →ₗ[ℂ] R.toStarSubalgebra :=
  (stageMap n).toLinearMap.comp (expectationMatrix n)

theorem expectation_mem (n : ℕ) (x : R.toStarSubalgebra) : expectation n x∈stageAlgebra n :=
  ⟨expectationMatrix n x,rfl⟩

theorem expectation_vector (n : ℕ) (x : R.toStarSubalgebra) :
    vectorMap (expectation n x)=(stageSpace n).starProjection (vectorMap x) := by
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective (stageVector n) (stageVector_injective n)).apply_symm_apply
      ((stageSpace n).orthogonalProjectionOnto (vectorMap x)))

theorem vector_mem_stageSpace (n : ℕ) (b : R.toStarSubalgebra) (hb : b∈stageAlgebra n) :
    vectorMap b∈stageSpace n := by
  obtain ⟨a,rfl⟩ := hb
  exact ⟨a,rfl⟩

theorem expectation_fixed (n : ℕ) (x : R.toStarSubalgebra) (hx : x∈stageAlgebra n) :
    expectation n x=x := by
  apply vectorMap_injective
  rw [expectation_vector]
  exact (stageSpace n).starProjection_eq_self_iff.mpr (vector_mem_stageSpace n x hx)

@[simp] theorem expectation_one (n : ℕ) : expectation n 1=1 :=
  expectation_fixed n 1 (stageAlgebra n).one_mem

theorem expectation_pairing (n : ℕ) (x b : R.toStarSubalgebra) (hb : b∈stageAlgebra n) :
    trace (star b*expectation n x)=trace (star b*x) := by
  have h := (stageSpace n).sub_starProjection_mem_orthogonal (vectorMap x)
    (vectorMap b) (vector_mem_stageSpace n b hb)
  rw [inner_sub_right,← expectation_vector,vectorMap_inner,vectorMap_inner] at h
  exact (sub_eq_zero.mp h).symm

theorem expectation_orthogonal (n : ℕ) (x b : R.toStarSubalgebra) (hb : b∈stageAlgebra n) :
    trace (star b*(x-expectation n x))=0 := by
  rw [mul_sub,map_sub,expectation_pairing n x b hb,sub_self]

theorem expectation_trace (n : ℕ) (x : R.toStarSubalgebra) : trace (expectation n x)=trace x := by
  simpa only [star_one,one_mul] using expectation_pairing n x 1 (stageAlgebra n).one_mem

theorem expectation_unique (n : ℕ) (x z : R.toStarSubalgebra) (hz : z∈stageAlgebra n)
    (horth : ∀ b∈stageAlgebra n, trace (star b*(x-z))=0) : expectation n x=z := by
  apply vectorMap_injective
  rw [expectation_vector]
  apply (stageSpace n).eq_starProjection_of_mem_orthogonal (vector_mem_stageSpace n z hz)
  intro v hv
  obtain ⟨a,rfl⟩ := hv
  change inner ℂ (vectorMap (stageMap n a)) (vectorMap x-vectorMap z)=0
  rw [← map_sub,vectorMap_inner]
  exact horth _ ⟨a,rfl⟩

theorem expectation_mul_left (n : ℕ) (a x : R.toStarSubalgebra) (ha : a∈stageAlgebra n) :
    expectation n (a*x)=a*expectation n x := by
  apply expectation_unique n _ _ ((stageAlgebra n).mul_mem ha (expectation_mem n x))
  intro b hb
  rw [← mul_sub]
  simpa only [star_mul,star_star,mul_assoc] using
    expectation_orthogonal n x (star a*b) ((stageAlgebra n).mul_mem ((stageAlgebra n).star_mem' ha) hb)

theorem expectation_mul_right (n : ℕ) (x a : R.toStarSubalgebra) (ha : a∈stageAlgebra n) :
    expectation n (x*a)=expectation n x*a := by
  apply expectation_unique n _ _ ((stageAlgebra n).mul_mem (expectation_mem n x) ha)
  intro b hb
  rw [← sub_mul,← mul_assoc,trace_cyclic,← mul_assoc]
  simpa only [star_mul,star_star,mul_assoc] using
    expectation_orthogonal n x (b*star a) ((stageAlgebra n).mul_mem hb ((stageAlgebra n).star_mem' ha))

theorem expectation_star (n : ℕ) (x : R.toStarSubalgebra) : expectation n (star x)=star (expectation n x) := by
  apply expectation_unique n _ _ (star_mem (expectation_mem n x))
  intro b hb
  rw [← star_sub,← star_mul,map_star,trace_cyclic]
  have h := expectation_orthogonal n x (star b) (star_mem hb)
  rw [star_star] at h
  rw [h,star_zero]

def realTrace : R.toStarSubalgebra →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp (trace.toLinearMap.restrictScalars ℝ)

theorem realTrace_faithful (a : R.toStarSubalgebra) (ha : realTrace (star a*a)=0) : a=0 := by
  apply trace_faithful a
  have hp := trace.map_nonneg (star_mul_self_nonneg a)
  exact Complex.ext ha hp.2.symm

theorem expectation_nonneg (n : ℕ) (x : R.toStarSubalgebra) (hx : 0≤x) : 0≤expectation n x := by
  apply trace_projection_nonneg realTrace (fun a ha => (trace.map_nonneg ha).1)
    (fun a b => congrArg Complex.re (trace_cyclic a b)) realTrace_faithful
    (stageAlgebra n) (expectation n) (expectation_mem n) (expectation_star n)
    (fun a b hb => congrArg Complex.re (expectation_pairing n a b hb)) x hx

def expectationPositive (n : ℕ) : R.toStarSubalgebra →ₚ[ℂ] R.toStarSubalgebra :=
  PositiveLinearMap.mk₀ (expectation n) (expectation_nonneg n)

theorem expectation_le_one (n : ℕ) (x : R.toStarSubalgebra) (hx : x≤1) : expectation n x≤1 := by
  have h := (expectationPositive n).monotone hx
  change expectation n x≤expectation n 1 at h
  simpa only [expectation_one] using h

theorem stageSpace_mono : Monotone stageSpace := by
  intro n m h v hv
  obtain ⟨a,ha⟩ := hv
  refine ⟨HyperfiniteConstruction.embed h a,?_⟩
  change vectorMap (stageMap m (HyperfiniteConstruction.embed h a))=v
  rw [← stageMap_compatible h a]
  exact ha

theorem expectation_vector_tendsto (x : R.toStarSubalgebra) :
    Filter.Tendsto (fun n => vectorMap (expectation n x)) Filter.atTop (nhds (vectorMap x)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨n,a,ha⟩ := finite_stage_vector_approximation x vacuum ε hε
  change ‖vectorMap (stageMap n a)-vectorMap x‖<ε at ha
  refine ⟨n,fun m hm => ?_⟩
  rw [dist_eq_norm,expectation_vector,norm_sub_rev,Submodule.starProjection_minimal]
  have hmem : vectorMap (stageMap n a)∈stageSpace m := stageSpace_mono hm ⟨a,rfl⟩
  apply lt_of_le_of_lt (ciInf_le ⟨0,Set.forall_mem_range.mpr (fun _ => norm_nonneg _)⟩
    (⟨vectorMap (stageMap n a),hmem⟩ : stageSpace m))
  rwa [norm_sub_rev]

theorem injective_starHom_nonneg {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (π : A →⋆ₐ[ℂ] B) (hπ : Function.Injective π) (a : A) (ha : 0≤π a) : 0≤a := by
  have hsa : IsSelfAdjoint a := by
    change star a=a
    apply hπ
    rw [map_star,ha.isSelfAdjoint.star_eq]
  rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) a hsa,
    ← hsa.map_spectrum_real π hπ]
  exact spectrum_nonneg_of_nonneg ha

theorem expectationMatrix_nonneg (n : ℕ) (x : R.toStarSubalgebra) (hx : 0≤x) :
    0≤expectationMatrix n x :=
  injective_starHom_nonneg (stageMap n) (stageMap_injective n) _ (expectation_nonneg n x hx)

theorem expectationMatrix_le_one (n : ℕ) (x : R.toStarSubalgebra) (hx : x≤1) :
    expectationMatrix n x≤1 := by
  apply sub_nonneg.mp
  apply injective_starHom_nonneg (stageMap n) (stageMap_injective n)
  rw [map_sub,map_one]
  exact sub_nonneg.mpr (expectation_le_one n x hx)

theorem finite_positive_contraction_approximation {ι : Type*} [Fintype ι]
    (x : ι → R.toStarSubalgebra) (hx : ∀ i, 0≤x i ∧ x i≤1) (ε : ℝ) (hε : 0<ε) :
    ∃ (n : ℕ) (a : ι → HyperfiniteConstruction.StageMatrix n),
      (∀ i, 0≤a i ∧ a i≤1) ∧ ∀ i, ‖vectorMap (stageMap n (a i)-x i)‖<ε := by
  have he (i : ι) : ∀ᶠ n in Filter.atTop, ‖vectorMap (expectation n (x i))-vectorMap (x i)‖<ε := by
    simpa only [dist_eq_norm] using (expectation_vector_tendsto (x i)).eventually
      (Metric.ball_mem_nhds (vectorMap (x i)) hε)
  obtain ⟨n,hn⟩ := (Filter.eventually_all.mpr he).exists
  refine ⟨n,fun i => expectationMatrix n (x i),fun i =>
    ⟨expectationMatrix_nonneg n _ (hx i).1,expectationMatrix_le_one n _ (hx i).2⟩,?_⟩
  intro i
  change ‖vectorMap (expectation n (x i)-x i)‖<ε
  rw [map_sub]
  exact hn i

end SynchronousBinary.Hyperfinite
