import SynchronousBinary.Tsirelson.SplitStabilityRows
import SynchronousBinary.Tsirelson.SplitStabilityCorrect
import SynchronousBinary.Tsirelson.SplitPolarMQ

/-! The quantitative correction to exact anticommuting Pauli axes in
the five-cycle case of §5.1. The first axis is kept fixed. The squared
trace errors are bounded uniformly in the matrix limit. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Weighted (MQ utrace)
open MatrixAnalysis Filter

namespace Stability
variable (d : ℕ → ℕ) (hd : ∀ k, 0 < d k)

def realTrace : MQ d →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp ((utrace d hd).restrictScalars ℝ)

lemma traceLaws_mq : TraceLaws (realTrace d hd) :=
  ⟨fun a b => congrArg Complex.re (matrixUltratrace_mul_comm d hd (hyperfilter ℕ) a b),
    matrixUltratrace_gram_nonneg d hd (hyperfilter ℕ)⟩

lemma polar_mq {U : MQ d} (hU : utrace d hd U = 0) :
    Polar (realTrace d hd) U := by
  intro P hp hpu W hw
  have he : utrace d hd P = utrace d hd (1-P) := by
    rw [← sub_eq_zero,← map_sub,hpu,hU]
  exact polar_correct_mq d hd P (1-P) hp hp.one_sub he W hw

theorem cycle_correct_fixed (T : Fin 5 → MQ d)
    (ht : ∀ i, IsSelfAdjoint (T i)) (hs : ∀ i, T i * T i = 1)
    (htr : utrace d hd (T 0) = 0) :
    ∃ B : MQ d, IsSelfAdjoint B ∧ B*B=1 ∧ T 0*B = -(B*T 0) ∧
    ∀ i, gram (utrace d hd)
      (((Cycle.x i : ℂ) • T 0 + (Cycle.y i : ℂ) • B) - T i)
        ≤ 53506 * score (utrace d hd) Cycle.M T := by
  obtain ⟨B,hB,hB₂,hab,hb⟩ := corrected_axis (traceLaws_mq d hd) (ht 0) (hs 0)
    (ht 1) (ht 4) (hs 1) (hs 4) (polar_mq d hd htr)
  refine ⟨B,hB,hB₂,hab,fun i => ?_⟩
  rw [Complex.coe_smul, Complex.coe_smul]
  exact row_bound (traceLaws_mq d hd) ht le_rfl hb i

end Stability

/-- Pauli correction with uniform error in every matrix limit. -/
theorem cycle_correct (R : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (T : Fin 5 → MQ d),
    (∀ i, IsSelfAdjoint (T i)) → (∀ i, T i * T i = 1) →
    (∀ i, utrace d hd (T i) = 0) →
    ∀ t : ℝ, 0 < t → score (utrace d hd) Cycle.M T ≤ R*t^2 →
      ∃ U V : MQ d, IsSelfAdjoint U ∧ IsSelfAdjoint V ∧ U*U=1 ∧ V*V=1 ∧
        U*V = -(V*U) ∧ ∀ i, gram (utrace d hd)
          (((Cycle.x i:ℂ) • U + (Cycle.y i:ℂ) • V) - T i) ≤ K*t^2 := by
  refine ⟨53506 * (|R|+1),by positivity,?_⟩
  intro d hd T ht hs htr t _ he
  obtain ⟨B,hB,hB₂,hab,hb⟩ := Stability.cycle_correct_fixed d hd T ht hs (htr 0)
  refine ⟨T 0,B,ht 0,hB,hs 0,hB₂,hab,fun i => (hb i).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right
    (by linarith [le_abs_self R]) (sq_nonneg t))) (by norm_num)

end SynchronousBinary.Tsirelson.Split
