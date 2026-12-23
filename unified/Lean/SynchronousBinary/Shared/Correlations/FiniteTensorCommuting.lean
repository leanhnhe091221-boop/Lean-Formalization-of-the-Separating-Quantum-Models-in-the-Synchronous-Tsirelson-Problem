import SynchronousBinary.Shared.Correlations.FiniteTensorCoordinates
import SynchronousBinary.Definitions.FiniteTensorStrategy
import SynchronousBinary.Shared.Projections.ProjectionSynchrony

/-! A finite tensor strategy is an actual commuting strategy on its tensor space. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open GrowthAnalysis CommutingStrategy
open scoped TensorProduct
variable {ι : Type*} {d e : ℕ}

lemma tensor_left_outcome (P : LocalSpace d →L[ℂ] LocalSpace d) (a : Bool) :
    outcome (TensorProduct.mapL P (1 : LocalSpace e →L[ℂ] LocalSpace e)) a=
    TensorProduct.mapL (outcome P a) 1 := by
  cases a
  · simp only [outcome,Bool.false_eq_true,↓reduceIte]
    apply ContinuousLinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => simp [TensorProduct.mapL_tmul,TensorProduct.sub_tmul]
  · rfl

lemma tensor_right_outcome (P : LocalSpace e →L[ℂ] LocalSpace e) (a : Bool) :
    outcome (TensorProduct.mapL (1 : LocalSpace d →L[ℂ] LocalSpace d) P) a=
    TensorProduct.mapL 1 (outcome P a) := by
  cases a
  · simp only [outcome,Bool.false_eq_true,↓reduceIte]
    apply ContinuousLinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => simp [TensorProduct.mapL_tmul,TensorProduct.tmul_sub]
  · rfl

theorem tensor_commuting_realization (E : ι → LocalSpace d →L[ℂ] LocalSpace d)
    (F : ι → LocalSpace e →L[ℂ] LocalSpace e) (ψ : BipartiteSpace d e)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i)) :
    ∃ (A B : ι → BipartiteSpace d e →L[ℂ] BipartiteSpace d e),
      (∀ i, IsStarProjection (A i)) ∧ (∀ i, IsStarProjection (B i)) ∧
      (∀ i j, Commute (A i) (B j)) ∧ table A B ψ=tensorTable E F ψ := by
  let A := fun i => TensorProduct.mapL (E i) (1 : LocalSpace e →L[ℂ] LocalSpace e)
  let B := fun i => TensorProduct.mapL (1 : LocalSpace d →L[ℂ] LocalSpace d) (F i)
  refine ⟨A,B,?_,?_,?_,?_⟩
  · intro i
    exact ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.mpr
      (tensor_projection_isSymmetricProjection (E i) 1 (hE i) (.one _))
  · intro i
    exact ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.mpr
      (tensor_projection_isSymmetricProjection 1 (F i) (.one _) (hF i))
  · intro i j
    change TensorProduct.mapL (E i) 1*TensorProduct.mapL 1 (F j)=
      TensorProduct.mapL 1 (F j)*TensorProduct.mapL (E i) 1
    simp only [←TensorProduct.mapL_mul,mul_one,one_mul]
  · funext i j a b
    unfold table
    dsimp only [A,B]
    rw [tensor_left_outcome,tensor_right_outcome,←TensorProduct.mapL_mul,mul_one,one_mul]
    rfl

end SynchronousBinary.QuantumCorrelations
