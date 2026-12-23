import SynchronousBinary.Eight.Words.IntervalWordCycleWeights
import SynchronousBinary.Eight.Words.IntervalWordQuadraticError
import SynchronousBinary.Eight.Clocks.ClockPartitionTraceExpansion

/-! The prescribed weight error bounds the actual grouped spectral Taylor
coefficient in cyclic coordinates, uniformly over the ambient algebra. -/
noncomputable section
namespace SynchronousBinary.IntervalWord
open Matrix MatrixSpectral ClockTrace
open scoped ComplexOrder BigOperators

theorem cycle_spectral_coefficient {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (htr : ∀ a b, ρ (a*b)=ρ (b*a))
    (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra) (hg : IsStarProjection g) :
    amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
      (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)=
      ∑ j, ∑ l, intervalWeight S p R j l*(Real.sqrt (ρ (star (g j l)*g j l)).re)^2 := by
  have hb := (cycle_geometry hm S p hS R).1
  have hx (i : Cycle S p R) : 0<cycleLevel S p R i :=
    lt_of_lt_of_le (by positivity : 0<1/(2:ℝ)^(7+S.sup id)) (hb i).1
  have h := (partition_trace_expansion N ρ hρ htr (cyclePartition hm S p R).label
    (cyclePartition hm S p R).surjective (cycleLevel S p R) hx (fun i => (hb i).2)
    256 (by norm_num) g hg).2.2.1
  simpa only [cycle_weight] using h

theorem cycle_spectral_error {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (Q : Fin m → Fin m → ℝ) (c₀ α : ℝ) (R : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (htr : ∀ a b, ρ (a*b)=ρ (b*a))
    (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra) (hg : IsStarProjection g)
    (ht : (∑ j, ρ (g j j))=1) :
    |amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
        (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)-
      (c₀+α*∑ j, ∑ l, Q j l*(Real.sqrt (ρ (star (g j l)*g j l)).re)^2)|≤
      maxWeightError hm S p Q c₀ α R := by
  rw [cycle_spectral_coefficient hm S p hS R N ρ hρ htr g hg]
  have h := position_quadratic_error hm S p hS Q c₀ α R ρ htr g hg ht
  have hx := positionLevel_bounds S p hS R
  rw [ClockPartition.quadratic_compression_weights _ (positionLabel_surjective S p R) _
    (fun i => (hx i).1) (fun i => (hx i).2) ρ htr g hg] at h
  simpa only [position_weight] using h

end SynchronousBinary.IntervalWord
