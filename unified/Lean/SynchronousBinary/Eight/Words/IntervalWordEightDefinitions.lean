import SynchronousBinary.Eight.Words.IntervalWordClockDefinitions
import SynchronousBinary.Eight.Clocks.ClockPartitionDefinitions
import SynchronousBinary.Shared.Traces.VonNeumannAmplification
import SynchronousBinary.Shared.Analysis.ScalarMatrixEmbedding
import SynchronousBinary.Shared.Traces.VonNeumannPositivePartTrace

/-! The actual eight projections: six scalar clock coordinates, the encoded
seventh projection, and the positive support of its Hamiltonian perturbation. -/
noncomputable section
namespace SynchronousBinary.IntervalWord
open HilbertMatrix MatrixSpectral ClockTrace
open scoped CStarAlgebra

def cycleEight {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra) (t : ℝ) :
    Fin 8 → (amplification (I := Cycle S p R ⊕ Cycle S p R) N).toStarSubalgebra :=
  let Φ := amplificationEquiv (I := Cycle S p R ⊕ Cycle S p R) N
  let G := Φ (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)
  let H₀ := Φ (scalarEmbedding (hamiltonian 256 (cycleLevel S p R)))
  ![Φ (scalarEmbedding (cycleClock S p R 0)),Φ (scalarEmbedding (cycleClock S p R 1)),
    Φ (scalarEmbedding (cycleClock S p R 2)),Φ (scalarEmbedding (cycleClock S p R 3)),
    Φ (scalarEmbedding (cycleClock S p R 4)),Φ (scalarEmbedding (cycleClock S p R 5)),
    G,VonNeumannOrder.support (amplification N) (H₀+t • G)⁺]

lemma cycleEight_clock {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra) (t : ℝ)
    (i : Fin 6) : cycleEight hm S p R N g t (i.castAdd 2)=
      amplificationEquiv N (scalarEmbedding (cycleClock S p R i)) := by
  fin_cases i <;> rfl

end SynchronousBinary.IntervalWord
