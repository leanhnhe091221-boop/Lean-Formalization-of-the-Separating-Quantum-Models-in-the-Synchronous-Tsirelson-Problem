import SynchronousBinary.Shared.Traces.TracialUltratraceDefinitions

/-! Positivity and faithfulness of the actual bounded-sequence quotient trace.
No operator-topology completeness or hyperfinite-factor construction is asserted here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.TracialUltrapower
open Filter
open scoped Topology ComplexOrder
variable {ι A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
variable (hτ : τ 1=1) (U : Ultrafilter ι)
include htr hτ

@[simp] theorem ultratrace_mk (a : BoundedSequence ι A) :
    ultratrace τ htr hτ U (quotientMk τ htr (U : Filter ι) a) =
      sequenceUltratrace τ U a := rfl

@[simp] theorem ultratrace_zero : ultratrace τ htr hτ U 0 = 0 := by
  exact sequenceUltratrace_zero τ hτ U

@[simp] theorem ultratrace_one : ultratrace τ htr hτ U 1 = 1 := by
  exact sequenceUltratrace_one τ hτ U

theorem ultratrace_add (x y : TraceQuotient τ htr (U : Filter ι)) :
    ultratrace τ htr hτ U (x + y) = ultratrace τ htr hτ U x + ultratrace τ htr hτ U y := by
  obtain ⟨a, rfl⟩ := quotientMk_surjective τ htr (U : Filter ι) x
  obtain ⟨B, rfl⟩ := quotientMk_surjective τ htr (U : Filter ι) y
  rw [← map_add]
  exact sequenceUltratrace_add τ hτ U a B

theorem ultratrace_smul (c : ℂ) (x : TraceQuotient τ htr (U : Filter ι)) :
    ultratrace τ htr hτ U (c • x) = c * ultratrace τ htr hτ U x := by
  obtain ⟨a, rfl⟩ := quotientMk_surjective τ htr (U : Filter ι) x
  exact sequenceUltratrace_smul τ hτ U c a

def ultratraceLinear : TraceQuotient τ htr (U : Filter ι) →ₗ[ℂ] ℂ where
  toFun := ultratrace τ htr hτ U
  map_add' := ultratrace_add τ htr hτ U
  map_smul' := ultratrace_smul τ htr hτ U

theorem ultratrace_star (x : TraceQuotient τ htr (U : Filter ι)) :
    ultratrace τ htr hτ U (star x) = star (ultratrace τ htr hτ U x) := by
  obtain ⟨a, rfl⟩ := quotientMk_surjective τ htr (U : Filter ι) x
  exact sequenceUltratrace_star τ hτ U a

theorem ultratrace_mul_comm (x y : TraceQuotient τ htr (U : Filter ι)) :
    ultratrace τ htr hτ U (x * y) = ultratrace τ htr hτ U (y * x) := by
  obtain ⟨a, rfl⟩ := quotientMk_surjective τ htr (U : Filter ι) x
  obtain ⟨B, rfl⟩ := quotientMk_surjective τ htr (U : Filter ι) y
  rw [← map_mul, ← map_mul]
  exact sequenceUltratrace_mul_comm τ htr hτ U a B

theorem ultratrace_gram_tendsto (a : BoundedSequence ι A) :
    Tendsto (fun i => (‖τ.toPreGNS (a.val i)‖ ^ 2 : ℂ)) (U : Filter ι)
      (𝓝 (ultratrace τ htr hτ U
        (star (quotientMk τ htr (U : Filter ι) a) * quotientMk τ htr (U : Filter ι) a))) := by
  rw [quotientMk_star, ← map_mul, ultratrace_mk]
  have h := sequenceUltratrace_tendsto τ hτ U (star a * a)
  change Tendsto (fun i => τ (star (a.val i) * a.val i)) _ _ at h
  have heq (i : ι) : (‖τ.toPreGNS (a.val i)‖ ^ 2 : ℂ) =
      τ (star (a.val i) * a.val i) := τ.preGNS_norm_sq (τ.toPreGNS (a.val i))
  simpa only [heq] using h

theorem ultratrace_gram_nonneg (x : TraceQuotient τ htr (U : Filter ι)) :
    0 ≤ (ultratrace τ htr hτ U (star x * x)).re := by
  obtain ⟨a, rfl⟩ := quotientMk_surjective τ htr (U : Filter ι) x
  apply ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp
    (ultratrace_gram_tendsto τ htr hτ U a))
  intro i
  simp only [Function.comp_def, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

theorem ultratrace_gram_im (x : TraceQuotient τ htr (U : Filter ι)) :
    (ultratrace τ htr hτ U (star x * x)).im = 0 := by
  obtain ⟨a, rfl⟩ := quotientMk_surjective τ htr (U : Filter ι) x
  apply tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp
    (ultratrace_gram_tendsto τ htr hτ U a))
  simpa only [Function.comp_def, ← Complex.ofReal_pow, Complex.ofReal_im] using
    (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ)) (U : Filter ι) (𝓝 0))

theorem ultratrace_faithful (x : TraceQuotient τ htr (U : Filter ι)) :
    ultratrace τ htr hτ U (star x * x) = 0 ↔ x = 0 := by
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := quotientMk_surjective τ htr (U : Filter ι) x
    apply (quotientMk_eq_zero_iff τ htr (U : Filter ι) a).mpr
    have h := Complex.continuous_re.continuousAt.tendsto.comp
      (ultratrace_gram_tendsto τ htr hτ U a)
    rw [hx] at h
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp h
    simpa only [Function.comp_def, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs
  · rintro rfl
    simp only [star_zero, mul_zero, ultratrace_zero]


@[simp] theorem diagonal_trace (a : A) :
    ultratrace τ htr hτ U (diagonal τ htr U a)=τ a := by
  apply tendsto_nhds_unique (sequenceUltratrace_tendsto τ hτ U ((constantSequence : A →⋆ₐ[ℂ] BoundedSequence ι A) a))
  exact tendsto_const_nhds

theorem diagonal_injective (hfaith : ∀ a, τ (star a*a)=0 → a=0) :
    Function.Injective (diagonal τ htr U) := by
  intro a b hab
  apply sub_eq_zero.mp
  apply hfaith (a-b)
  have hz : diagonal τ htr U (a-b)=0 := by rw [map_sub,hab,sub_self]
  have ht := diagonal_trace τ htr hτ U (star (a-b)*(a-b))
  rw [map_mul,map_star,hz,star_zero,mul_zero,ultratrace_zero τ htr hτ U] at ht
  exact ht.symm


end SynchronousBinary.TracialUltrapower
