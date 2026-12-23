import SynchronousBinary.Shared.Rigidity.CompressorKazhdan
import SynchronousBinary.Shared.Rigidity.CompressorShearTraceGap
import SynchronousBinary.Matrix.Subalgebras.MatrixMarkovPoincare
import SynchronousBinary.Shared.Analysis.UnitaryRepresentationGenerators

/-! The proved compressor Kazhdan bound gives an actual matrix trace gap and
coordinate Markov powers inducing the expectation onto its representation commutant. -/

namespace SynchronousBinary.Compressor

open MatrixAnalysis Filter
open scoped Topology

theorem exists_uniform_generatorTuple_matrixGap :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      ∀ (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n) (L : Ultrafilter ℕ), (L : Filter ℕ) ≤ atTop →
        ∀ (φ : GroupQ →* unitary (MatrixTracialQuotient dims (L : Filter ℕ))),
          ∃ V : (n : ℕ) → Fin 48 → UnitaryMatrix (dims n),
            (∀ j, matrixTupleClass dims V (L : Filter ℕ) j = (φ (generatorTuple j)).val) ∧
            MatrixMarkovSpectralGap dims V hd L κ :=
  exists_uniform_generatorTuple_matrixGap_of_shear integralShear_hasFiniteHilbertKazhdanSet

theorem exists_uniform_generatorTuple_expectation :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      ∀ (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n) (L : Ultrafilter ℕ)
        (hL : (L : Filter ℕ) ≤ atTop)
        (φ : GroupQ →* unitary (MatrixTracialQuotient dims (L : Filter ℕ))),
        ∃ (V : (n : ℕ) → Fin 48 → UnitaryMatrix (dims n)) (ell : ℕ → ℕ),
          (∀ j, matrixTupleClass dims V (L : Filter ℕ) j = (φ (generatorTuple j)).val) ∧
          MatrixMarkovSpectralGap dims V hd L κ ∧
          (∀ n, 0 < ell n) ∧ Tendsto ell (L : Filter ℕ) atTop ∧
          (matrixUniformMarkovPower dims V hd ell).quotientMap (L : Filter ℕ) =
            matrixRelativeExpectation dims V hd L hL ∧
          (∀ k : ℕ → ℕ, Tendsto k (L : Filter ℕ) atTop → (∀ᶠ n in (L : Filter ℕ), k n ≤ ell n) →
            (matrixUniformMarkovPower dims V hd k).quotientMap (L : Filter ℕ) =
              matrixRelativeExpectation dims V hd L hL) ∧
          LinearMap.range (matrixRelativeExpectation dims V hd L hL) =
            (unitaryRepresentationCommutant φ ⊤).toSubalgebra.toSubmodule ∧
          (∀ x : MatrixTracialQuotient dims (L : Filter ℕ),
            κ * ‖matrixHilbertEmbedding dims hd L (x - matrixRelativeExpectation dims V hd L hL x)‖ ^ 2 ≤
              matrixMarkovEnergy dims V hd L x) := by
  obtain ⟨κ, hκ, hκ1, hmodels⟩ := exists_uniform_generatorTuple_matrixGap
  refine ⟨κ, hκ, hκ1, ?_⟩
  intro dims hd L hL φ
  obtain ⟨V, hV, hgap⟩ := hmodels dims hd L hL φ
  obtain ⟨ell, hpos, ht, he, hs⟩ :=
    exists_matrixMarkovDiagonal_inducing_expectation dims V hd L hL κ hgap
  have hcomm : matrixRelativeCommutant dims V (L : Filter ℕ) =
      unitaryRepresentationCommutant φ ⊤ := by
    rw [unitaryRepresentationCommutant_eq_generatorCommutant φ ⊤ generatorTuple generatorTuple_generates]
    unfold matrixRelativeCommutant
    rw [show matrixTupleClass dims V (L : Filter ℕ) =
      (fun j => (φ (generatorTuple j)).val) from funext hV]
  refine ⟨V, ell, hV, hgap, hpos, ht, he, hs, ?_, ?_⟩
  · rw [matrixRelativeExpectation_range, hcomm]
  · exact matrixRelativeExpectation_poincare_sq dims V hd L hL κ hgap

end SynchronousBinary.Compressor
