import SynchronousBinary.Tsirelson.WeightedTriangle
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Probability.CDF

/-! §18.1. Increasing eigenvalue functions for a general bounded self-adjoint
element. The law is the pushforward of Lebesgue measure on (0,1] by a
bounded monotone function, with no diffuse assumption and no restrictions
on the atoms. We take increasing order for all three spectral lists. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn

open scoped ComplexOrder CStarAlgebra CompactlySupported Topology
open Set MeasureTheory ProbabilityTheory Filter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

/-- A compactly supported law on the real line admits an increasing
quantile defined on all of ℝ. Off [0,1] its values are immaterial. -/
theorem quantile_map (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (K : ℝ) (hK : 0 ≤ K) (hμ : ∀ᵐ t ∂μ, t ∈ Icc (-K) K) :
    ∃ q : ℝ → ℝ, Monotone q ∧ (∀ t, |q t| ≤ K) ∧
      (volume.restrict (Ioc (0:ℝ) 1)).map q = μ := by
  have top : cdf μ K = 1 := by
    have he : Iic K =ᵐ[μ] (univ : Set ℝ) := by
      filter_upwards [hμ] with x hx
      exact propext ⟨fun _ => trivial, fun _ => hx.2⟩
    rw [cdf_eq_real, measureReal_congr he, probReal_univ]
  let S := fun u : ℝ => {x : ℝ | -K ≤ x ∧ min u 1 ≤ cdf μ x}
  have upper (u) : K ∈ S u := ⟨by linarith, top.symm ▸ min_le_right _ _⟩
  have ne (u) : (S u).Nonempty := ⟨_,upper u⟩
  have low (u) : BddBelow (S u) := ⟨-K,fun _ h => h.1⟩
  let q := fun u => sInf (S u)
  have mono : Monotone q := fun _ _ h => csInf_le_csInf (low _) (ne _)
    (fun _ hx => ⟨hx.1, (min_le_min_right _ h).trans hx.2⟩)
  have bounded (u) : |q u| ≤ K :=
    abs_le.mpr ⟨le_csInf (ne u) (fun _ h => h.1),csInf_le (low u) (upper u)⟩
  have hi (u : ℝ) : min u 1 ≤ cdf μ (q u) := by
    rw [← (cdf μ).iInf_Ioi_eq]
    refine le_ciInf fun r => ?_
    obtain ⟨s,hs,hlt⟩ := exists_lt_of_csInf_lt (ne u) (show sInf (S u) < r.val from r.property)
    exact hs.2.trans (monotone_cdf μ hlt.le)
  refine ⟨q,mono,bounded,?_⟩
  apply Measure.ext_of_Iic
  intro t
  have pre : q ⁻¹' Iic t ∩ Ioc 0 1 = Ioc 0 (cdf μ t) := by
    ext u
    constructor
    · rintro ⟨h,hu,hu'⟩
      refine ⟨hu,?_⟩
      exact (min_eq_left hu').symm.trans_le ((hi u).trans (monotone_cdf μ h))
    · rintro ⟨hu,hu'⟩
      have ht : -K ≤ t := by
        by_contra! ht
        have he : Iic t =ᵐ[μ] (∅ : Set ℝ) := by
          filter_upwards [hμ] with x hx
          exact propext ⟨fun h => False.elim (not_lt.mpr hx.1 ((show x ≤ t from h).trans_lt ht)),
            fun h => False.elim h⟩
        rw [cdf_eq_real, measureReal_congr he, measureReal_empty] at hu'
        exact hu.not_ge hu'
      exact ⟨csInf_le (low u) (show t ∈ S u from ⟨ht,(min_le_left _ _).trans hu'⟩),
        hu,hu'.trans (cdf_le_one μ t)⟩
  rw [Measure.map_apply mono.measurable measurableSet_Iic,
    Measure.restrict_apply (mono.measurable measurableSet_Iic), pre, Real.volume_Ioc,
    sub_zero, ofReal_cdf]

section Spectrum
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) {X : A} (hX : IsSelfAdjoint X)

abbrev Window (K : ℝ) := Icc (-K) K

def compactState (X : A) (hX : IsSelfAdjoint X) :
    C_c(Window ‖X‖,ℝ) →ₚ[ℝ] ℝ where
  toFun f := (τ (cfcHomSuperset hX (Dual.real_spectrum_subset X le_rfl) f.toContinuousMap)).re
  map_add' f g := by
    let F := cfcHomSuperset hX (Dual.real_spectrum_subset X le_rfl)
    change (τ (F (f.toContinuousMap + g.toContinuousMap))).re = _
    rw [map_add,map_add,Complex.add_re]
  map_smul' a f := by
    let F := cfcHomSuperset hX (Dual.real_spectrum_subset X le_rfl)
    change (τ (F (a • f.toContinuousMap))).re = a * _
    rw [map_smul, Dual.real_trace_smul]
  monotone' f g h := by
    apply (Complex.le_def.mp (τ.monotone _)).1
    unfold cfcHomSuperset
    apply cfcHom_mono
    exact fun x => h ⟨x.val,Dual.real_spectrum_subset X le_rfl x.property⟩

def increasingLaw (X : A) (q : ℝ → ℝ) : Prop :=
  Monotone q ∧ (∀ t, |q t| ≤ ‖X‖) ∧
    ∀ k : ℕ, (∫ t in (0:ℝ)..1, (q t)^k) = (τ (X^k)).re

/-- Existence of a bounded eigenvalue function, in increasing order. -/
theorem exists_law (hτ : τ 1 = 1) (X : A) (hX : IsSelfAdjoint X) :
    ∃ q, increasingLaw τ X q := by
  let F := cfcHomSuperset hX (Dual.real_spectrum_subset X le_rfl)
  let ν := RealRMK.rieszMeasure (compactState τ X hX)
  have test (f : C(Window ‖X‖,ℝ)) : (∫ x, f x ∂ν) = (τ (F f)).re :=
    RealRMK.integral_rieszMeasure (compactState τ X hX)
      (⟨f,HasCompactSupport.of_compactSpace _⟩ : C_c(Window ‖X‖,ℝ))
  have : IsProbabilityMeasure ν := by
    constructor
    have h := test 1
    rw [map_one,hτ] at h
    have he : ν.real univ = 1 := by simpa using h
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_one]
      using congrArg ENNReal.ofReal he
  let μ : Measure ℝ := ν.map Subtype.val
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
  have hμ : ∀ᵐ t ∂μ, t ∈ Icc (-‖X‖) ‖X‖ := by
    apply ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Icc |>.mpr
    exact .of_forall fun x => x.property
  obtain ⟨q,hq,hb,he⟩ := quantile_map μ ‖X‖ (norm_nonneg _) hμ
  refine ⟨q,hq,hb,fun k => ?_⟩
  let f := fun t : ℝ => t^k
  have hc : Continuous f := by unfold f; fun_prop
  calc
    _ = ∫ t, f t ∂μ := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← he,
        integral_map hq.measurable.aemeasurable hc.aestronglyMeasurable]
    _ = ∫ x, f x.val ∂ν := integral_map measurable_subtype_coe.aemeasurable hc.aestronglyMeasurable
    _ = (τ (cfc f X)).re := by
      rw [cfc_apply _ _ hX hc.continuousOn]
      exact test ⟨_,hc.comp continuous_subtype_val⟩
    _ = _ := by rw [show cfc f X = X^k from cfc_pow_id X k hX]

end Spectrum
end SynchronousBinary.Tsirelson.Weighted.Horn
