import SynchronousBinary.Shared.Traces.TracialOperatorProduct
import SynchronousBinary.Shared.Traces.TracialFiniteOperators
import SynchronousBinary.Shared.Analysis.CStarNormLift

/- Generalized from the corresponding MatrixTrace*, MatrixWOT*, MatrixFinite*,
   MatrixOperatorProduct, MatrixNormControlledRepresentatives and MatrixBoundedTraceBall
   proofs in this project, adapted from
   https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization
   revision 216c052eafb48cc89ef2c7d7061800b18962d72c (ThomGame/Analysis).
   Uses actual C-star bounded sequences and their proved trace-null quotient. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace SynchronousBinary.TracialUltrapower
open Filter
open SynchronousBinary.MatrixAnalysis
open scoped Topology ComplexOrder
variable {ι A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a)) (hτ : τ 1=1) (U : Ultrafilter ι)
variable [Nontrivial A]

noncomputable def productToFinite :
    OperatorProduct ι A →⋆ₐ[ℂ] FiniteOperatorAlgebra τ htr hτ U :=
  (finiteEmbedding τ htr hτ U).comp
    ((quotientStarAlgHom τ htr (U : Filter ι)).comp ((operatorProductEquiv (ι := ι) (A := A))).toStarAlgHom)

theorem productToFinite_apply (a : OperatorProduct ι A) :
    productToFinite τ htr hτ U a = finiteEmbedding τ htr hτ U
      (quotientMk τ htr (U : Filter ι) ((operatorProductEquiv (ι := ι) (A := A)) a)) := rfl

theorem finiteEmbedding_norm (x : TraceQuotient τ htr (U : Filter ι)) :
    ‖finiteEmbedding τ htr hτ U x‖ = ‖leftRepresentation τ htr hτ U x‖ := rfl

theorem exists_matrixRepresentative_bounded (x : TraceQuotient τ htr (U : Filter ι))
    (K : ℝ) (hK : 0 ≤ K) (hx : ‖leftRepresentation τ htr hτ U x‖ ≤ K) :
    ∃ bseq : BoundedSequence ι A, (∀ i, ‖(bseq.val i)‖ ≤ 2 * K) ∧
      quotientMk τ htr (U : Filter ι) bseq = x := by
  obtain ⟨a, rfl⟩ := quotientMk_surjective τ htr (U : Filter ι) x
  let p := ((operatorProductEquiv (ι := ι) (A := A))).symm a
  have hp : productToFinite τ htr hτ U p =
      finiteEmbedding τ htr hτ U (quotientMk τ htr (U : Filter ι) a) := by
    rw [productToFinite_apply, show (operatorProductEquiv (ι := ι) (A := A)) p = a from
      ((operatorProductEquiv (ι := ι) (A := A))).apply_symm_apply a]
  obtain ⟨b, hb, heq⟩ := exists_cstar_norm_lift (productToFinite τ htr hτ U) p K hK
    (by rw [hp, finiteEmbedding_norm]; exact hx)
  refine ⟨(operatorProductEquiv (ι := ι) (A := A)) b, ?_, ?_⟩
  · intro i
    exact (operatorProduct_apply_norm_le b i).trans hb
  · apply finiteEmbedding_injective τ htr hτ U
    rw [← productToFinite_apply, ← hp]
    exact heq

theorem exists_matrixRepresentative_norm_le (x : TraceQuotient τ htr (U : Filter ι)) :
    ∃ bseq : BoundedSequence ι A,
      (∀ i, ‖(bseq.val i)‖ ≤ 2 * ‖leftRepresentation τ htr hτ U x‖) ∧
      quotientMk τ htr (U : Filter ι) bseq = x :=
  exists_matrixRepresentative_bounded τ htr hτ U x _ (norm_nonneg _) le_rfl

theorem exists_matrixSelfAdjointRepresentative_bounded
    (x : TraceQuotient τ htr (U : Filter ι)) (hx : IsSelfAdjoint x)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ‖leftRepresentation τ htr hτ U x‖ ≤ K) :
    ∃ bseq : BoundedSequence ι A, IsSelfAdjoint bseq ∧
      (∀ i, ‖(bseq.val i)‖ ≤ K) ∧ quotientMk τ htr (U : Filter ι) bseq = x := by
  obtain ⟨a, rfl⟩ := quotientMk_surjective τ htr (U : Filter ι) x
  let p := ((operatorProductEquiv (ι := ι) (A := A))).symm a
  let φ := productToFinite τ htr hτ U
  have hp : φ p = finiteEmbedding τ htr hτ U (quotientMk τ htr (U : Filter ι) a) := by
    rw [show φ p = productToFinite τ htr hτ U p from rfl, productToFinite_apply,
      show (operatorProductEquiv (ι := ι) (A := A)) p = a from
        ((operatorProductEquiv (ι := ι) (A := A))).apply_symm_apply a]
  have hsp : IsSelfAdjoint (φ p) := hp ▸ hx.map (finiteEmbedding τ htr hτ U)
  have hreal : φ (realPart p : OperatorProduct ι A) = φ p := by
    rw [map_realPart, hsp.coe_realPart]
  obtain ⟨b, hbs, hb, heq⟩ := exists_selfAdjoint_norm_lift φ (realPart p) (realPart p).property K hK
    (by rw [hreal, hp, finiteEmbedding_norm]; exact hbound)
  refine ⟨(operatorProductEquiv (ι := ι) (A := A)) b, hbs.map ((operatorProductEquiv (ι := ι) (A := A))), ?_, ?_⟩
  · intro i
    exact (operatorProduct_apply_norm_le b i).trans hb
  · apply finiteEmbedding_injective τ htr hτ U
    change φ b = finiteEmbedding τ htr hτ U (quotientMk τ htr (U : Filter ι) a)
    rw [heq, hreal, hp]



open Filter
open scoped Topology

end SynchronousBinary.TracialUltrapower
