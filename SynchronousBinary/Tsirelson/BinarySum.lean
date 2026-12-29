import SynchronousBinary.Tsirelson.BinaryModels
import SynchronousBinary.FiniteTensorStrategyCoordinates
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Orthogonal direct sums of the local Hilbert spaces. The two diagonal
tensor blocks are orthogonal, including after either of the binary outcomes. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
namespace SynchronousBinary.Tsirelson.Binary
open GrowthAnalysis QuantumCorrelations CommutingStrategy
open scoped TensorProduct ComplexOrder InnerProductSpace
variable {ι : Type}
namespace SumStrategy

abbrev Pair (H K : Type) := WithLp 2 (H × K)
variable {H K L M : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M]

def inc₁ : H →ₗᵢ[ℂ] Pair H K :=
  (((WithLp.linearEquiv 2 ℂ (H × K)).symm.toLinearMap).comp
    (LinearMap.inl ℂ H K)).isometryOfInner (by
      intro x y
      change inner ℂ x y + inner ℂ (0 : K) 0 = _
      simp)

def inc₂ : K →ₗᵢ[ℂ] Pair H K :=
  (((WithLp.linearEquiv 2 ℂ (H × K)).symm.toLinearMap).comp
    (LinearMap.inr ℂ H K)).isometryOfInner (by
      intro x y
      change inner ℂ (0 : H) 0 + inner ℂ x y = _
      simp)

def block (P : H →L[ℂ] H) (R : K →L[ℂ] K) : Pair H K →L[ℂ] Pair H K :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H K
  e.symm.toContinuousLinearMap.comp ((P.prodMap R).comp e.toContinuousLinearMap)

lemma block_proj [CompleteSpace H] [CompleteSpace K]
    {P : H →L[ℂ] H} {R : K →L[ℂ] K} (hp : IsStarProjection P) (hr : IsStarProjection R) :
    IsStarProjection (block P R) := by
  apply ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.mpr
  constructor
  · apply LinearMap.ext
    intro x
    change WithLp.toLp 2 ((P*P) x.ofLp.1,(R*R) x.ofLp.2) =
      WithLp.toLp 2 (P x.ofLp.1,R x.ofLp.2)
    rw [hp.isIdempotentElem.eq,hr.isIdempotentElem.eq]
  · intro x y
    have he := (ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.mp hp).isSymmetric
    have hf := (ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.mp hr).isSymmetric
    exact congrArg₂ (· + ·) (he x.ofLp.1 y.ofLp.1) (hf x.ofLp.2 y.ofLp.2)

lemma on_left (P : H →L[ℂ] H) (R : K →L[ℂ] K) (a : Bool) (x : H) :
    outcome (block P R) a (inc₁ x) = inc₁ (outcome P a x) := by
  have h : block P R (inc₁ x) = inc₁ (P x) := by
    change WithLp.toLp 2 (P x,R 0) = WithLp.toLp 2 (P x,0)
    rw [map_zero]
  cases a <;> simp [outcome,h]

lemma on_right (P : H →L[ℂ] H) (R : K →L[ℂ] K) (a : Bool) (x : K) :
    outcome (block P R) a (inc₂ x) = inc₂ (outcome R a x) := by
  have h : block P R (inc₂ x) = inc₂ (R x) := by
    change WithLp.toLp 2 (P 0,R x) = WithLp.toLp 2 (0,R x)
    rw [map_zero]
  cases a <;> simp [outcome,h]

abbrev diag₁ : H ⊗[ℂ] L →ₗᵢ[ℂ] Pair H K ⊗[ℂ] Pair L M :=
  TensorProduct.mapIsometry inc₁ inc₁
abbrev diag₂ : K ⊗[ℂ] M →ₗᵢ[ℂ] Pair H K ⊗[ℂ] Pair L M :=
  TensorProduct.mapIsometry inc₂ inc₂

lemma orth (x : H ⊗[ℂ] L) (y : K ⊗[ℂ] M) :
    inner ℂ (diag₁ (K := K) (M := M) x) (diag₂ y) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z h g => simp only [map_add,inner_add_left,h,g,add_zero]
  | tmul x z =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y w h g => simp only [map_add,inner_add_right,h,g,add_zero]
    | tmul y w =>
      have h : inner ℂ (inc₁ (K := K) x) (inc₂ y) = 0 := by
        change inner ℂ x (0:H) + inner ℂ (0:K) y = 0
        simp
      simp [diag₁,diag₂,TensorProduct.inner_tmul,h]

variable (P : H →L[ℂ] H) (R : K →L[ℂ] K) (S : L →L[ℂ] L) (T : M →L[ℂ] M)
  (a b : Bool)
lemma apply_left (x : H ⊗[ℂ] L) :
    TensorProduct.mapL (outcome (block P R) a) (outcome (block S T) b) (diag₁ x) =
      diag₁ (TensorProduct.mapL (outcome P a) (outcome S b) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z h g => simp only [map_add,h,g]
  | tmul x z => simp [diag₁, on_left]

lemma apply_right (y : K ⊗[ℂ] M) :
    TensorProduct.mapL (outcome (block P R) a) (outcome (block S T) b) (diag₂ y) =
      diag₂ (TensorProduct.mapL (outcome R a) (outcome T b) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y z h g => simp only [map_add,h,g]
  | tmul y z => simp [diag₂, on_right]

end SumStrategy
end SynchronousBinary.Tsirelson.Binary
