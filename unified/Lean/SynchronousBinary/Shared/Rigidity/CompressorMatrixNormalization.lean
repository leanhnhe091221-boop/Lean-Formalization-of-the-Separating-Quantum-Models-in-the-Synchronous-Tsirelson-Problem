import SynchronousBinary.Shared.Rigidity.CompressorMatrixInternality
import SynchronousBinary.Shared.Rigidity.CompressorPositiveTraceGap
import SynchronousBinary.Reference.Construction.ReferenceConstructionCompressorInternalNormalization

/-! Unconditional normalization for the specified compressor and the resulting Lambda obstruction. -/

namespace SynchronousBinary.Compressor

open MatrixAnalysis Filter

theorem exists_positive_matrix_internal_commutant (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (L : Ultrafilter ℕ) (hL : (L : Filter ℕ) ≤ atTop)
    (φ : GroupQ →* unitary (MatrixTracialQuotient dims (L : Filter ℕ))) :
    ∃ A : (n : ℕ) → StarSubalgebra ℂ (CMatrix (dims n)),
      unitaryRepresentationCommutant φ positiveSubgroup = matrixInternalQuotient dims A (L : Filter ℕ) ∧
      starSubalgebraCenter (unitaryRepresentationCommutant φ positiveSubgroup) =
        matrixInternalQuotient dims (fun n => starSubalgebraCenter (A n)) (L : Filter ℕ) := by
  obtain ⟨V, hV, hgap⟩ := exists_positiveGeneratorTuple_matrixGap dims hd L hL φ
  have hcomm : matrixRelativeCommutant dims V (L : Filter ℕ) =
      unitaryRepresentationCommutant φ positiveSubgroup := by
    rw [unitaryRepresentationCommutant_eq_generatorCommutant φ positiveSubgroup
      positiveGeneratorTuple positiveGeneratorTuple_generates]
    unfold matrixRelativeCommutant
    rw [show matrixTupleClass dims V (L : Filter ℕ) =
      (fun j => (φ (positiveGeneratorTuple j)).val) from funext hV]
  obtain ⟨A, _, hA, hcenter⟩ :=
    exists_matrixALT_internal_relative_commutant_and_center dims V hd L hL positiveMarkovGapConstant hgap
  exact ⟨A, hcomm ▸ hA, hcomm ▸ hcenter⟩

theorem matrixCentralizer_normalized (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (L : Ultrafilter ℕ) (hL : (L : Filter ℕ) ≤ atTop)
    (φ : GroupQ →* unitary (MatrixTracialQuotient dims (L : Filter ℕ))) :
    ∀ g, φ g ∈ Subgroup.normalizer
      (Subgroup.centralizer (Set.range (φ.comp positiveSubgroup.subtype)) :
        Set (unitary (MatrixTracialQuotient dims (L : Filter ℕ)))) := by
  let (n : ℕ) : NeZero (dims n) := ⟨Nat.ne_of_gt (hd n)⟩
  obtain ⟨A, hA, _⟩ := exists_positive_matrix_internal_commutant dims hd L hL φ
  obtain ⟨D, hD, _⟩ := exists_matrix_internal_commutant dims hd L hL φ
  exact Construction.compressor_matrixCentralizer_normalized dims L φ ⟨A, hA⟩ ⟨D, hD⟩

end SynchronousBinary.Compressor

namespace SynchronousBinary.Construction

open MatrixAnalysis Filter

theorem lambda_matrix_J_eq_one (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (L : Ultrafilter ℕ) (hL : (L : Filter ℕ) ≤ atTop)
    (φ : Lambda.GroupLambda →* unitary (MatrixTracialQuotient dims (L : Filter ℕ))) :
    φ Lambda.JElement = 1 := by
  let (n : ℕ) : NeZero (dims n) := ⟨Nat.ne_of_gt (hd n)⟩
  let ψ := (φ.comp Double.toLambda).comp (Double.copyHom false)
  obtain ⟨A, hA, _⟩ := Compressor.exists_positive_matrix_internal_commutant dims hd L hL ψ
  obtain ⟨D, hD, _⟩ := Compressor.exists_matrix_internal_commutant dims hd L hL ψ
  exact lambda_matrix_J_eq_one_of_internal_commutants dims L φ ⟨A, hA⟩ ⟨D, hD⟩

end SynchronousBinary.Construction
