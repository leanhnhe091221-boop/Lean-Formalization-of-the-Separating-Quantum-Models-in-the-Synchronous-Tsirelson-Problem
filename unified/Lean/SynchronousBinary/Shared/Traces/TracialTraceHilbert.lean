import SynchronousBinary.Shared.Traces.TracialUltratrace
import Mathlib.Analysis.InnerProductSpace.Completion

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

def TraceSpace (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (_hτ : τ 1=1) (U : Ultrafilter ι) : Type _ := TraceQuotient τ htr (U : Filter ι)

instance traceSpaceAddCommGroup : AddCommGroup (TraceSpace τ htr hτ U) :=
  inferInstanceAs (AddCommGroup (TraceQuotient τ htr (U : Filter ι)))

instance traceSpaceModule : Module ℂ (TraceSpace τ htr hτ U) :=
  inferInstanceAs (Module ℂ (TraceQuotient τ htr (U : Filter ι)))

def traceSpaceEquiv : TraceQuotient τ htr (U : Filter ι) ≃ₗ[ℂ] TraceSpace τ htr hτ U :=
  LinearEquiv.refl ℂ _

@[instance_reducible] noncomputable def traceInnerCore : InnerProductSpace.Core ℂ (TraceSpace τ htr hτ U) where
  inner x y := ultratrace τ htr hτ U
    (star ((traceSpaceEquiv τ htr hτ U).symm x) * (traceSpaceEquiv τ htr hτ U).symm y)
  conj_inner_symm x y := by
    change star (ultratrace τ htr hτ U _) = ultratrace τ htr hτ U _
    rw [← ultratrace_star, star_mul, star_star]
  re_inner_nonneg x := ultratrace_gram_nonneg τ htr hτ U _
  add_left x y z := by
    rw [map_add, star_add, add_mul, ultratrace_add]
  smul_left x y c := by
    rw [map_smul, star_smul, smul_mul_assoc, ultratrace_smul]
    rfl
  definite x hx := by
    apply (traceSpaceEquiv τ htr hτ U).symm.injective
    exact (ultratrace_faithful τ htr hτ U _).mp hx

noncomputable instance traceSpaceNormedAddCommGroup : NormedAddCommGroup (TraceSpace τ htr hτ U) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := traceInnerCore τ htr hτ U)

noncomputable instance traceSpaceInnerProductSpace : InnerProductSpace ℂ (TraceSpace τ htr hτ U) :=
  letI := traceInnerCore τ htr hτ U
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (TraceSpace τ htr hτ U))

theorem traceSpace_inner (x y : TraceQuotient τ htr (U : Filter ι)) :
    inner ℂ (traceSpaceEquiv τ htr hτ U x) (traceSpaceEquiv τ htr hτ U y) =
      ultratrace τ htr hτ U (star x * y) := rfl

theorem traceSpace_norm (x : TraceQuotient τ htr (U : Filter ι)) :
    ‖traceSpaceEquiv τ htr hτ U x‖ = Real.sqrt (ultratrace τ htr hτ U (star x * x)).re := rfl

theorem traceSpace_norm_tendsto (a : BoundedSequence ι A) :
    Tendsto (fun i => ‖τ.toPreGNS (a.val i)‖) (U : Filter ι)
      (𝓝 ‖traceSpaceEquiv τ htr hτ U (quotientMk τ htr (U : Filter ι) a)‖) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    (ultratrace_gram_tendsto τ htr hτ U a)
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp h
  simpa only [Function.comp_def, ← Complex.ofReal_pow, Complex.ofReal_re,
    Real.sqrt_sq (norm_nonneg _), traceSpace_norm] using hs

abbrev TraceHilbert := UniformSpace.Completion (TraceSpace τ htr hτ U)

noncomputable def hilbertEmbedding : TraceQuotient τ htr (U : Filter ι) →ₗ[ℂ] TraceHilbert τ htr hτ U :=
  UniformSpace.Completion.toComplₗᵢ.toLinearMap.comp (traceSpaceEquiv τ htr hτ U).toLinearMap

theorem hilbertEmbedding_injective : Function.Injective (hilbertEmbedding τ htr hτ U) :=
  (UniformSpace.Completion.toComplₗᵢ : TraceSpace τ htr hτ U →ₗᵢ[ℂ] TraceHilbert τ htr hτ U).injective.comp
    (traceSpaceEquiv τ htr hτ U).injective

theorem hilbertEmbedding_dense : DenseRange (hilbertEmbedding τ htr hτ U) := by
  exact UniformSpace.Completion.denseRange_coe.comp
    (traceSpaceEquiv τ htr hτ U).surjective.denseRange
    (UniformSpace.Completion.continuous_coe (TraceSpace τ htr hτ U))

theorem hilbertEmbedding_inner (x y : TraceQuotient τ htr (U : Filter ι)) :
    inner ℂ (hilbertEmbedding τ htr hτ U x) (hilbertEmbedding τ htr hτ U y) =
      ultratrace τ htr hτ U (star x * y) := by
  exact UniformSpace.Completion.inner_coe (𝕜 := ℂ)
    (traceSpaceEquiv τ htr hτ U x) (traceSpaceEquiv τ htr hτ U y)

end SynchronousBinary.TracialUltrapower
