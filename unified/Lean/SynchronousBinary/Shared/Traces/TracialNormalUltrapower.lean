import SynchronousBinary.Shared.Traces.TracialWOTIdentification
import SynchronousBinary.Shared.Analysis.BicommutantWeakClosure
import SynchronousBinary.Shared.Traces.VonNeumannPositiveNormality
import SynchronousBinary.Shared.Analysis.CStarPositiveClamp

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

theorem operatorAlgebra_wotClosed :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' (operatorAlgebra τ htr hτ U :
      Set (TraceHilbert τ htr hτ U →L[ℂ] TraceHilbert τ htr hτ U))) := by
  have he : ContinuousLinearMapWOT.ofCLM '' (operatorAlgebra τ htr hτ U :
      Set (TraceHilbert τ htr hτ U →L[ℂ] TraceHilbert τ htr hτ U))=
      (wOTAlgebra τ htr hτ U : Set _) := by
    ext T
    constructor
    · rintro ⟨S,hS,rfl⟩
      exact hS
    · intro hT
      exact ⟨T.toCLM,hT,rfl⟩
  rw [he]
  exact wOTAlgebra_isClosed τ htr hτ U

def vonNeumannAlgebra : VonNeumannAlgebra (TraceHilbert τ htr hτ U) :=
  Bicommutant.ofWOTClosed (operatorAlgebra τ htr hτ U)
    (operatorAlgebra_wotClosed τ htr hτ U)

theorem finiteTrace_normal_positive :
    VonNeumannProjection.NormalOnPositive (vonNeumannAlgebra τ htr hτ U)
      (finitePositiveTrace τ htr hτ U) := by
  apply VonNeumannProjection.normal_positive_of_vector _ _ (hilbertEmbedding τ htr hτ U 1)
  intro T
  rfl

theorem exists_normal_tracial_ultrapower (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ (M : VonNeumannAlgebra (TraceHilbert τ htr hτ U))
      (σ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (F : TraceQuotient τ htr (U : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra),
      σ 1=1 ∧ (∀ a b, σ (a*b)=σ (b*a)) ∧
      (∀ a, σ (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnPositive M σ ∧
      ∀ x, σ (F x)=ultratrace τ htr hτ U x := by
  refine ⟨vonNeumannAlgebra τ htr hτ U,finitePositiveTrace τ htr hτ U,
    finiteEquiv τ htr hτ U hU,finiteTrace_one τ htr hτ U,
    finiteTrace_mul_comm τ htr hτ U,?_,finiteTrace_normal_positive τ htr hτ U,?_⟩
  · exact fun a => (finiteTrace_faithful τ htr hτ U a).mp
  · exact finiteEquiv_trace τ htr hτ U hU

def operatorProductEval (i : ι) : OperatorProduct ι A →⋆ₐ[ℂ] A where
  toFun a := a i
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

theorem finite_positive_contraction_lift (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (T : FiniteOperatorAlgebra τ htr hτ U) (hT : 0≤T) (hT1 : T≤1) :
    ∃ B : BoundedSequence ℕ A, (∀ n, 0≤B.val n ∧ B.val n≤1) ∧
      finiteEmbedding τ htr hτ U (quotientMk τ htr (U : Filter ℕ) B)=T := by
  obtain ⟨x,hx⟩ := finiteEmbedding_surjective τ htr hτ U hU T
  obtain ⟨B,hB⟩ := quotientMk_surjective τ htr (U : Filter ℕ) x
  let a := (operatorProductEquiv (ι := ℕ) (A := A)).symm B
  let φ := productToFinite τ htr hτ U
  have ha : φ a=T := by
    rw [productToFinite_apply,(operatorProductEquiv (ι := ℕ) (A := A)).apply_symm_apply,hB,hx]
  let b := cstarPositiveClamp (realPart a : OperatorProduct ℕ A)
  let C := operatorProductEquiv b
  refine ⟨C,?_,?_⟩
  · intro n
    have he : C.val n=cstarPositiveClamp (operatorProductEval (A := A) n (realPart a)) :=
      map_cstarPositiveClamp (operatorProductEval (A := A) n) (realPart a) (realPart a).property
    have hp : 0≤C.val n := by rw [he]; exact cstarPositiveClamp_nonneg _
    refine ⟨hp,(CStarAlgebra.norm_le_one_iff_of_nonneg _ hp).mp ?_⟩
    exact (operatorProduct_apply_norm_le b n).trans (cstarPositiveClamp_norm_le _)
  · change φ (cstarPositiveClamp (realPart a : OperatorProduct ℕ A))=T
    rw [map_cstarPositiveClamp φ _ (realPart a).property,map_realPart,ha,hT.isSelfAdjoint.coe_realPart,
      cstarPositiveClamp_eq_self T hT hT1]

end SynchronousBinary.TracialUltrapower
