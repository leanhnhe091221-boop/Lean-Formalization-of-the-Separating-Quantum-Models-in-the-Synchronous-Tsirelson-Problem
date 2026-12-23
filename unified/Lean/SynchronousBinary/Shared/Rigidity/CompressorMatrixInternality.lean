import SynchronousBinary.Shared.Rigidity.CompressorMatrixTraceGap
import SynchronousBinary.Matrix.ALT.MatrixALTTheorem5_2

/-! Coordinate algebras for the commutant of every actual compressor representation. -/

namespace SynchronousBinary.Compressor

open MatrixAnalysis Filter

theorem exists_matrix_internal_commutant (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (L : Ultrafilter ℕ) (hL : (L : Filter ℕ) ≤ atTop)
    (φ : GroupQ →* unitary (MatrixTracialQuotient dims (L : Filter ℕ))) :
    ∃ A : (n : ℕ) → StarSubalgebra ℂ (CMatrix (dims n)),
      unitaryRepresentationCommutant φ ⊤ = matrixInternalQuotient dims A (L : Filter ℕ) ∧
      starSubalgebraCenter (unitaryRepresentationCommutant φ ⊤) =
        matrixInternalQuotient dims (fun n => starSubalgebraCenter (A n)) (L : Filter ℕ) := by
  obtain ⟨κ, _, _, hmodels⟩ := exists_uniform_generatorTuple_matrixGap
  obtain ⟨V, hV, hgap⟩ := hmodels dims hd L hL φ
  have hcomm : matrixRelativeCommutant dims V (L : Filter ℕ) =
      unitaryRepresentationCommutant φ ⊤ := by
    rw [unitaryRepresentationCommutant_eq_generatorCommutant φ ⊤ generatorTuple generatorTuple_generates]
    unfold matrixRelativeCommutant
    rw [show matrixTupleClass dims V (L : Filter ℕ) =
      (fun j => (φ (generatorTuple j)).val) from funext hV]
  obtain ⟨A, _, hA, hcenter⟩ :=
    exists_matrixALT_internal_relative_commutant_and_center dims V hd L hL κ hgap
  exact ⟨A, hcomm ▸ hA, hcomm ▸ hcenter⟩

end SynchronousBinary.Compressor
