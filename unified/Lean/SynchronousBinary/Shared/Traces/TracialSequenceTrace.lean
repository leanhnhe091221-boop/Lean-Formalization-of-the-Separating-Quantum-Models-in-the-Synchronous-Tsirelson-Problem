import SynchronousBinary.Shared.Traces.TracialBoundedSequences
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-! The scalar ultralimit of a normalized positive trace on bounded sequences. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.TracialUltrapower
open Filter
open scoped Topology ComplexOrder
variable {ι A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a)) (L : Filter ι)

omit htr L in
theorem traceTwoNorm_le (hτ : τ 1=1) (a : A) : ‖τ.toPreGNS a‖ ≤ ‖a‖ := by
  have hone : ‖τ.toPreGNS 1‖ = 1 := by
    simp [PositiveLinearMap.preGNS_norm_def,hτ]
  simpa only [mul_one,hone] using traceTwoNorm_mul_left τ a 1

omit htr L in
theorem norm_trace_le_traceTwoNorm (hτ : τ 1=1) (a : A) : ‖τ a‖ ≤ ‖τ.toPreGNS a‖ := by
  have hone : ‖τ.toPreGNS 1‖ = 1 := by
    simp [PositiveLinearMap.preGNS_norm_def,hτ]
  have h := norm_inner_le_norm (𝕜 := ℂ) (τ.toPreGNS 1) (τ.toPreGNS a)
  simpa [PositiveLinearMap.preGNS_inner_def,hone] using h

def sequenceUltratrace (U : Ultrafilter ι) (a : BoundedSequence ι A) : ℂ :=
  limUnder (U : Filter ι) (fun i => τ (a.val i))

variable (hτ : τ 1=1) (U : Ultrafilter ι)
include hτ

theorem sequenceUltratrace_tendsto (a : BoundedSequence ι A) :
    Tendsto (fun i => τ (a.val i)) (U : Filter ι) (𝓝 (sequenceUltratrace τ U a)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨C,_,hC⟩ := BoundedSequence.bound a
  let f : ι → ℂ := fun i => τ (a.val i)
  have hbound : ∀ i, f i ∈ Metric.closedBall (0 : ℂ) C := by
    intro i
    simpa only [Metric.mem_closedBall,dist_zero_right] using
      (norm_trace_le_traceTwoNorm τ hτ (a.val i)).trans ((traceTwoNorm_le τ hτ _).trans (hC i))
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds (U.map f)
    (le_principal_iff.mpr (by
      change ∀ᶠ i in (U : Filter ι), f i ∈ Metric.closedBall (0 : ℂ) C
      exact Eventually.of_forall hbound))
  exact ⟨z,hz⟩

@[simp] theorem sequenceUltratrace_zero : sequenceUltratrace τ U 0=0 := by
  apply tendsto_nhds_unique (sequenceUltratrace_tendsto τ hτ U 0)
  change Tendsto (fun _ : ι => τ 0) _ _
  simpa only [map_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ι => (0:ℂ)) (U : Filter ι) (𝓝 0))

@[simp] theorem sequenceUltratrace_one : sequenceUltratrace τ U 1=1 := by
  apply tendsto_nhds_unique (sequenceUltratrace_tendsto τ hτ U 1)
  change Tendsto (fun _ : ι => τ 1) _ _
  simpa only [hτ] using
    (tendsto_const_nhds : Tendsto (fun _ : ι => (1:ℂ)) (U : Filter ι) (𝓝 1))

theorem sequenceUltratrace_add (a b : BoundedSequence ι A) :
    sequenceUltratrace τ U (a+b)=sequenceUltratrace τ U a+sequenceUltratrace τ U b := by
  apply tendsto_nhds_unique (sequenceUltratrace_tendsto τ hτ U (a+b))
  change Tendsto (fun i => τ (a.val i+b.val i)) _ _
  simpa only [map_add] using
    (sequenceUltratrace_tendsto τ hτ U a).add (sequenceUltratrace_tendsto τ hτ U b)

theorem sequenceUltratrace_sub (a b : BoundedSequence ι A) :
    sequenceUltratrace τ U (a-b)=sequenceUltratrace τ U a-sequenceUltratrace τ U b := by
  apply tendsto_nhds_unique (sequenceUltratrace_tendsto τ hτ U (a-b))
  change Tendsto (fun i => τ (a.val i-b.val i)) _ _
  simpa only [map_sub] using
    (sequenceUltratrace_tendsto τ hτ U a).sub (sequenceUltratrace_tendsto τ hτ U b)

theorem sequenceUltratrace_smul (z : ℂ) (a : BoundedSequence ι A) :
    sequenceUltratrace τ U (z • a)=z*sequenceUltratrace τ U a := by
  apply tendsto_nhds_unique (sequenceUltratrace_tendsto τ hτ U (z • a))
  change Tendsto (fun i => τ (z • a.val i)) _ _
  simpa only [map_smul,smul_eq_mul] using (sequenceUltratrace_tendsto τ hτ U a).const_mul z

theorem sequenceUltratrace_star (a : BoundedSequence ι A) :
    sequenceUltratrace τ U (star a)=star (sequenceUltratrace τ U a) := by
  apply tendsto_nhds_unique (sequenceUltratrace_tendsto τ hτ U (star a))
  change Tendsto (fun i => τ (star (a.val i))) _ _
  simpa only [map_star] using (sequenceUltratrace_tendsto τ hτ U a).star

include htr in
theorem sequenceUltratrace_mul_comm (a b : BoundedSequence ι A) :
    sequenceUltratrace τ U (a*b)=sequenceUltratrace τ U (b*a) := by
  apply tendsto_nhds_unique (sequenceUltratrace_tendsto τ hτ U (a*b))
  change Tendsto (fun i => τ (a.val i*b.val i)) _ _
  have h := sequenceUltratrace_tendsto τ hτ U (b*a)
  change Tendsto (fun i => τ (b.val i*a.val i)) _ _ at h
  simpa only [htr] using h

theorem sequenceUltratrace_null (a : BoundedSequence ι A)
    (ha : a ∈ nullIdeal τ htr (U : Filter ι)) : sequenceUltratrace τ U a=0 := by
  apply tendsto_nhds_unique (sequenceUltratrace_tendsto τ hτ U a)
  exact squeeze_zero_norm (fun i => norm_trace_le_traceTwoNorm τ hτ (a.val i)) ha

theorem sequenceUltratrace_eq_of_null_sub (a b : BoundedSequence ι A)
    (hab : a-b ∈ nullIdeal τ htr (U : Filter ι)) :
    sequenceUltratrace τ U a=sequenceUltratrace τ U b := by
  apply sub_eq_zero.mp
  rw [← sequenceUltratrace_sub τ hτ U]
  exact sequenceUltratrace_null τ htr hτ U _ hab


end SynchronousBinary.TracialUltrapower
