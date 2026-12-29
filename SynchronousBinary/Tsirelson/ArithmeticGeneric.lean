import SynchronousBinary.Tsirelson.ArithmeticPrimitive
import SynchronousBinary.Tsirelson.ArithmeticLiftFraction
import SynchronousBinary.Tsirelson.ArithmeticPowerAssembly
import SynchronousBinary.Tsirelson.GapIndependentPrimitive
import SynchronousBinary.Tsirelson.GapLiftPrimitive
import SynchronousBinary.Tsirelson.WordCoordinateLift

/-! One generic inverse-chart point supplies the weighted equation,
the common power basis and all three tests in Proposition 9.2. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.GapChart
open Filter Topology

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {T : GapChart κ} {z : GapVector}

set_option maxHeartbeats 900000 in
theorem IsGeneric.power_source (hg : T.IsGeneric z) (hz : z ∈ T.U)
    (hi : AlgebraicIndependent ℚ z)
    (ha : ∀ i, IsAlgebraic (relativeField z) (T.normalized z i)) :
    Nonempty (T.PowerSource z) := by
  obtain ⟨θ,hθ,had,hv⟩ := finite_primitive (relativeField z) (T.normalized z) ha
  obtain ⟨A,b,hb,hb',he⟩ := weighted_primitive (T.positive z hz 7).ne' hi hθ
  obtain ⟨f,hf⟩ := exists_lift (T := T) hi had hb
  let D := (minpoly (relativeField z) θ).natDegree
  let K := IntermediateField.adjoin (parameterField (invGaps z)) ({θ} : Set ℝ)
  obtain ⟨hu,hc⟩ := coordinates_adjoin hz (θ := θ) (fun j => primitive_tower hi (hv j))
  have hpow {v : ℝ} (h : v ∈ K) :
      ∃ p : Polynomial (parameterField (invGaps z)), p.natDegree < D ∧
        Polynomial.aeval (b * θ) p = v := relative_power hi hθ hb hb' h
  refine ⟨⟨D,A,fun p H => (f p H : ℂ),hf.equation hg A he,?_,?_,
    hg.sum_fraction hz,?_,hg.pair_fraction hz⟩⟩
  · intro hl
    apply hf.coordinates hg _ D hl
    · intro j
      apply hpow
      cases j with
      | none => exact K.one_mem
      | some j => exact hu j
    intro j
    cases j with
    | none => exact Lifts.one T z
    | some j => exact lift_unused hz j
  · intro j hl
    apply hf.coordinates hg _ D hl
    · intro k
      apply hpow
      by_cases hk : k = j
      · simp [omitted,hk]
      simpa [omitted,hk] using hu k
    intro k
    by_cases hk : k = j
    · simpa [omitted,hk] using Lifts.one T z
    simpa [omitted,hk] using lift_unused hz k
  · intro i j hl
    apply hf.coordinates hg _ D hl
    · intro k
      apply hpow
      fin_cases k
      · exact hc j
      · exact hc i
    intro k
    fin_cases k
    · exact lift_coeff hz j
    · exact lift_coeff hz i

/-- The Appendix A hypotheses concern ordinary real points only.
All equations, exceptional polynomials and matrices needed along
specializing integer directions are constructed in the proof. -/
theorem of_generic [Nonempty κ] (T : GapChart κ)
    (hc : IsConnected T.U) (hM : AnalyticOnNhd ℝ T.M T.U)
    (hR : AnalyticOnNhd ℝ T.R T.U) (hu : AnalyticOnNhd ℝ T.unused T.U)
    (hscale : ∀ y ∈ T.U, ∀ᶠ t in 𝓝 (1:ℝ),
      T.M (t • y) = t • T.M y ∧ T.R (t • y) = t • T.R y ∧ T.unused (t • y) = t • T.unused y)
    (hg : ∀ y ∈ T.U, AlgebraicIndependent ℚ y → T.GenericInput y) :
    Nonempty T.AlgebraicData := by
  obtain ⟨y,hy,hi,hg'⟩ := T.generic_point hc hM hR hu hscale
  have g := hg y hy hi
  obtain ⟨B⟩ := IsGeneric.power_source hg' hy hi g.algebraic
  exact B.algebraic_data hy g

end SynchronousBinary.Tsirelson.Word.GapChart
