import SynchronousBinary.Tsirelson.ArithmeticCoordinates
import SynchronousBinary.Tsirelson.WordBaire

/-! A common generic specialization for all normalized functions on an
inverse chart, obtained before any choice of line or primitive element. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter Topology

abbrev FunctionIndex (κ : Type*) := κ ⊕ ((Fin 8 × Fin 8) ⊕ (Fin 8 × Fin 8))

namespace GapChart
variable {κ : Type*} (T : GapChart κ)

/-- The scale-invariant values of the unused gaps and the two arrays. -/
def normalized (z : GapVector) : FunctionIndex κ → ℝ :=
  Sum.elim (fun j => T.unused z j / z 7)
    (Sum.elim (fun ij => T.M z ij.1 ij.2 / z 7) (fun ij => T.R z ij.1 ij.2 / z 7))

variable [Fintype κ]

theorem normalized_analytic (hM : AnalyticOnNhd ℝ T.M T.U)
    (hR : AnalyticOnNhd ℝ T.R T.U) (hu : AnalyticOnNhd ℝ T.unused T.U) :
    ∀ j, AnalyticOnNhd ℝ (fun z => T.normalized z j) T.U := by
  intro j z hz
  have hz7 := (ContinuousLinearMap.proj 7 : GapVector →L[ℝ] ℝ).analyticAt z
  have hne := (T.positive z hz 7).ne'
  have coeff (A : GapVector → GapArray) (h : AnalyticOnNhd ℝ A T.U) (i j : Fin 8) :
      AnalyticAt ℝ (fun y => A y i j / y 7) z := by
    have hi := ((ContinuousLinearMap.proj i : GapArray →L[ℝ] GapVector).analyticAt _).comp
      (h z hz)
    exact (((ContinuousLinearMap.proj j : GapVector →L[ℝ] ℝ).analyticAt _).comp hi).div hz7 hne
  rcases j with j|(⟨i,j⟩|⟨i,j⟩)
  · exact (((ContinuousLinearMap.proj j : (κ → ℝ) →L[ℝ] ℝ).analyticAt _).comp
      (hu z hz)).div hz7 hne
  · exact coeff T.M hM i j
  · exact coeff T.R hR i j


/-- One inverse chart point controls every rational polynomial relation on
the full positive chart, including rescaling by the free level height. -/
theorem generic_point (hc : IsConnected T.U) (hM : AnalyticOnNhd ℝ T.M T.U)
    (hR : AnalyticOnNhd ℝ T.R T.U) (hu : AnalyticOnNhd ℝ T.unused T.U)
    (hscale : ∀ y ∈ T.U, ∀ᶠ t in 𝓝 (1:ℝ),
      T.M (t • y) = t • T.M y ∧ T.R (t • y) = t • T.R y ∧ T.unused (t • y) = t • T.unused y) :
    ∃ z ∈ T.U, AlgebraicIndependent ℚ z ∧
      ∀ p : MvPolynomial (Fin 8 ⊕ FunctionIndex κ) ℚ,
      MvPolynomial.aeval (Sum.elim (fun i => (z i)⁻¹) (T.normalized z)) p = 0 →
        ∀ y ∈ T.U, ∀ H : ℝ,
          MvPolynomial.aeval (Sum.elim (fun i => H / y i) (T.normalized y)) p = 0 := by
  apply exists_scaled_specialization T.isOpen hc.isPreconnected hc.nonempty T.positive
    T.normalized (T.normalized_analytic hM hR hu)
  intro y hy
  filter_upwards [hscale y hy, eventually_ne_nhds (one_ne_zero : (1:ℝ) ≠ 0)]
    with t h ht
  funext j
  rcases j with j|(⟨i,j⟩|⟨i,j⟩) <;>
    simp [normalized,h.1,h.2.1,h.2.2,mul_div_mul_left _ _ ht]

end GapChart
end SynchronousBinary.Tsirelson.Word
