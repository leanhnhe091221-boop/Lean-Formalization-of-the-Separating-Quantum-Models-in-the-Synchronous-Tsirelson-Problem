import SynchronousBinary.Eight.Words.IntervalWordEightDefinitions
import SynchronousBinary.Eight.Words.IntervalWordClockData
import SynchronousBinary.Eight.Clocks.ClockScalarIdentities
import SynchronousBinary.Eight.Clocks.ClockPartitionNormalization
import SynchronousBinary.Shared.Analysis.RepresentedAmplifiedTrace

/-! The actual eight operators are projections, and their first six normalized
moments are precisely the scalar clock table needed by rigidity. -/
noncomputable section
namespace SynchronousBinary.IntervalWord
open HilbertMatrix MatrixSpectral
open scoped ComplexOrder CStarAlgebra

theorem cycleClock_isProjection {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ) (i : Fin 6) : IsStarProjection (cycleClock S p R i) := by
  obtain ⟨hr,_,hx,hx1,hinj,hrec,h₀,_⟩ := cycle_clock_data hm S p hS R
  obtain ⟨h0,h1,h2,h3,h4,h5,_⟩ := ClockScalar.scalar_clock_identities (cycleLevel S p R)
    (finRotate ((word m S p R).length-1+1)).symm (cycleDigit S p R)
    (1/BinaryWord.periodicFraction (word m S p R)) hr hx hx1 hinj
    (by simpa only [Equiv.symm_symm] using hrec) (cycleOrigin S p R) h₀
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem cycleEight_isProjection {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra)
    (hg : IsStarProjection g) (t : ℝ) (i : Fin 8) :
    IsStarProjection (cycleEight hm S p R N g t i) := by
  have hs (j : Fin 6) := ((cycleClock_isProjection hm S p hS R j).map
    (scalarEmbedding (A := N.toStarSubalgebra))).map (amplificationEquiv N)
  obtain ⟨_,_,hx,hx1,_⟩ := cycle_clock_data hm S p hS R
  fin_cases i
  · exact hs 0
  · exact hs 1
  · exact hs 2
  · exact hs 3
  · exact hs 4
  · exact hs 5
  · exact (ClockPartition.compression_isProjection (cyclePartition hm S p R).label
      (fun j => ⟨(cyclePartition hm S p R).first j,(cyclePartition hm S p R).label_first j⟩)
      (cycleLevel S p R) (fun j => (hx j).le) hx1 g hg).map (amplificationEquiv N)
  · exact VonNeumannOrder.support_isProjection _ _

theorem cycleEight_clock_moments {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (hρ : ρ 1=1)
    (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra) (t : ℝ) (i j : Fin 6) :
    1/(2*(word m S p R).length:ℂ)*
      representedTrace (amplificationEquiv N) ρ
        (cycleEight hm S p R N g t (i.castAdd 2)*cycleEight hm S p R N g t (j.castAdd 2))=
      ClockScalar.trace (cycleClock S p R i*cycleClock S p R j) := by
  rw [cycleEight_clock,cycleEight_clock,←map_mul,←map_mul,representedTrace_map]
  simp only [scalarEmbedding_apply,map_smul,hρ,smul_eq_mul,mul_one]
  have hc : Fintype.card (Cycle S p R)=(word m S p R).length :=
    (Fintype.card_fin _).trans (cycle_length hm S p R)
  simp only [ClockScalar.trace,hc,Matrix.trace,Matrix.diag_apply,div_eq_mul_inv,one_mul,mul_comm]

end SynchronousBinary.IntervalWord
