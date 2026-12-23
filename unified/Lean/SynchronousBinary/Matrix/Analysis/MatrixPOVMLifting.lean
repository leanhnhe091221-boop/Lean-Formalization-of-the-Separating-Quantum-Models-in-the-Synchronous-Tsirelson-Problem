import SynchronousBinary.Matrix.Spectral.MatrixPositiveContractionLifting
import SynchronousBinary.Shared.Analysis.PositiveEffectsNormalization
import SynchronousBinary.Shared.Projections.POVMMomentBounds

/-! Simultaneous exact POVM representatives in the concrete matrix ultraproduct.
The normalization error tends to zero in normalized Hilbert--Schmidt norm. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Filter
open scoped Topology MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem matrixFinite_povm_lift {I : Type*} [Fintype I] [Nonempty I]
    (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (T : I → MatrixFiniteOperatorAlgebra dims hd U)
    (hT : ∀ i, 0≤T i) (hs : ∑ i, T i=1) :
    ∃ B : I → BoundedMatrixSequence dims,
      (∀ i n, 0≤(B i).val n) ∧ (∀ n, ∑ i, (B i).val n=1) ∧
      ∀ i, matrixFiniteEmbedding dims hd U (matrixQuotientMk dims (U : Filter ℕ) (B i))=T i := by
  classical
  have hT1 (i : I) : T i≤1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun j _ => hT j) (Finset.mem_univ i)
  choose A hA he using fun i => matrixFinite_positive_contraction_lift dims hd U hU (T i) (hT i) (hT1 i)
  have hsum : matrixQuotientMk dims (U : Filter ℕ) (∑ i, A i)=
      matrixQuotientMk dims (U : Filter ℕ) 1 := by
    apply matrixFiniteEmbedding_injective dims hd U
    simpa only [map_sum,map_one,he] using hs
  have ht : Tendsto (fun n => hsNorm ((∑ i, (A i).val n)-1)) (U : Filter ℕ) (𝓝 0) := by
    have h := (matrixQuotientMk_eq_iff dims (U : Filter ℕ) (∑ i, A i) 1).mp hsum
    simpa only [AddSubmonoidClass.coe_finsetSum,Finset.sum_apply,
      OneMemClass.coe_one,Pi.one_apply] using h
  choose C hC hCs hCe using fun n => normalize_positive_effects (fun i => (A i).val n)
    (fun i => (hA i n).1) (fun i => (hA i n).2) (dims n)
  let B (i : I) : BoundedMatrixSequence dims :=
    ⟨fun n => C n i,1,zero_le_one,fun n => by
      let : NeZero (dims n) := ⟨Nat.ne_of_gt (hd n)⟩
      exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (hC n i)).mpr
        (matrix_povm_component_le_one (C n) (hC n) (hCs n) i)⟩
  refine ⟨B,(fun i n => hC n i),hCs,?_⟩
  intro i
  have hBA : matrixQuotientMk dims (U : Filter ℕ) (B i)=matrixQuotientMk dims (U : Filter ℕ) (A i) := by
    apply (matrixQuotientMk_eq_iff dims (U : Filter ℕ) (B i) (A i)).mpr
    have h := ht.const_mul 2
    rw [mul_zero] at h
    exact squeeze_zero (fun n => hsNorm_nonneg _) (fun n => hCe n i) h
  rw [hBA,he]

end SynchronousBinary.MatrixAnalysis
