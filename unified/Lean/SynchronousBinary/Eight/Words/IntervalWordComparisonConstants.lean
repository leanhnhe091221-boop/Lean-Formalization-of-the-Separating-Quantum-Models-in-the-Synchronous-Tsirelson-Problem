import SynchronousBinary.Eight.Words.IntervalWordReplacementLimit
import SynchronousBinary.Shared.Projections.SpectralGapBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
noncomputable section
namespace SynchronousBinary.IntervalWord

theorem cycle_comparison_uniform_constant {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ R : ℕ,
      cycleComparisonError S p R=C*((word m S p R).length:ℝ)/(2:ℝ)^((3*(R:ℝ))/2) := by
  refine ⟨2/(257*(1/(2:ℝ)^(7+S.sup id)))*Real.sqrt 150,by positivity,fun R => ?_⟩
  rw [cycleComparisonError,cycleReplacementError,Real.sqrt_div (by positivity),
    Real.sqrt_mul (by norm_num : (0:ℝ)≤150),Real.sqrt_sq (by positivity)]
  have he : Real.sqrt ((2:ℝ)^(3*R))=(2:ℝ)^((3*(R:ℝ))/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    congr 1
    push_cast
    ring
  rw [he]
  ring

theorem cycle_comparison_uniform_parameters {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ R : ℕ,
      cycleComparisonError S p R=C*((word m S p R).length:ℝ)/(2:ℝ)^((3*(R:ℝ))/2) ∧
      0<FiniteSpectral.expansionRadius (ClockTrace.levels 256 (cycleLevel S p R)) ∧
      0≤cycleRemainderConstant S p R := by
  obtain ⟨C,hC,he⟩ := cycle_comparison_uniform_constant S p
  refine ⟨C,hC,fun R => ⟨he R,FiniteSpectral.expansionRadius_pos _,?_⟩⟩
  have hS := FiniteSpectral.sylvesterBound_nonneg (ClockTrace.levels 256 (cycleLevel S p R))
  unfold cycleRemainderConstant FiniteSpectral.normalFormBound
  positivity

end SynchronousBinary.IntervalWord
