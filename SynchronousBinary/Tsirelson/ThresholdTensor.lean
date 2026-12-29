import SynchronousBinary.CompletedSpatialTensor
import SynchronousBinary.TracialGNSRight
import SynchronousBinary.VonNeumannCStarOrder
import Mathlib.Topology.Algebra.StarSubalgebra
import Mathlib.Tactic

/-! Tensoring two tracial systems. For the filler construction it is enough
to have pairwise independent commuting copies. The trace on this norm-closed
spatial tensor product is the vector state of the tensor of GNS vacua. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open scoped ComplexOrder InnerProductSpace TensorProduct
open GrowthAnalysis TracialGNS UniformSpace

structure Model where
  A : Type
  [alg : CStarAlgebra A]
  [ord : PartialOrder A]
  [sord : StarOrderedRing A]
  tr : A →ₚ[ℂ] ℂ
  unit : tr 1 = 1
  cyclic : ∀ a b, tr (a*b) = tr (b*a)

attribute [instance] Model.alg Model.ord Model.sord

namespace Model
variable (D E : Model)

abbrev Hilb := CompletedTensor (H := D.tr.GNS) (K := E.tr.GNS)
abbrev Op := Hilb D E →L[ℂ] Hilb D E
def pureOp (a : D.A) (b : E.A) : Op D E :=
  completedSpatial (D.tr.gnsStarAlgHom a) (E.tr.gnsStarAlgHom b)
def pool : Submodule ℂ (Op D E) :=
  Submodule.span ℂ {x | ∃ a b, pureOp D E a b = x}

theorem pure_mem (a : D.A) (b : E.A) : pureOp D E a b ∈ pool D E :=
  Submodule.subset_span ⟨a,b,rfl⟩

theorem pure_mul (a c : D.A) (b d : E.A) :
    pureOp D E a b * pureOp D E c d = pureOp D E (a*c) (b*d) := by
  simp only [pureOp, map_mul, completedSpatial_mul]

theorem pure_star (a : D.A) (b : E.A) : star (pureOp D E a b) = pureOp D E (star a) (star b) := by
  simp only [pureOp, map_star, completedSpatial_star]

theorem pure_one : pureOp D E 1 1 = 1 := by
  simp only [pureOp, map_one, completedSpatial_one]

theorem pool_mul {x y : Op D E} (hx : x ∈ pool D E) (hy : y ∈ pool D E) : x*y ∈ pool D E := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,b,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c,d,rfl⟩ := hy
      rw [pure_mul]
      exact pure_mem _ _ _ _
    | zero => rw [mul_zero]; exact (pool D E).zero_mem
    | add y z _ _ h₁ h₂ => rw [mul_add]; exact (pool D E).add_mem h₁ h₂
    | smul c y _ h => rw [mul_smul_comm]; exact (pool D E).smul_mem c h
  | zero => rw [zero_mul]; exact (pool D E).zero_mem
  | add x z _ _ h₁ h₂ => rw [add_mul]; exact (pool D E).add_mem h₁ h₂
  | smul c x _ h => rw [smul_mul_assoc]; exact (pool D E).smul_mem c h

theorem pool_star {x : Op D E} (hx : x ∈ pool D E) : star x ∈ pool D E := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,b,rfl⟩ := hx
    rw [pure_star]
    exact pure_mem _ _ _ _
  | zero => rw [star_zero (Op D E)]; exact (pool D E).zero_mem
  | add x z _ _ h₁ h₂ => rw [star_add x z]; exact (pool D E).add_mem h₁ h₂
  | smul c x _ h => rw [star_smul]; exact (pool D E).smul_mem _ h

theorem pool_one : (1 : Op D E) ∈ pool D E := by rw [← pure_one]; exact pure_mem _ _ _ _

def poolAlg : StarSubalgebra ℂ (Op D E) where
  carrier := pool D E
  zero_mem' := (pool D E).zero_mem
  one_mem' := pool_one D E
  add_mem' := (pool D E).add_mem
  mul_mem' := pool_mul D E
  star_mem' := pool_star D E
  algebraMap_mem' z := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (pool D E).smul_mem z (pool_one D E)

private lemma semiTop (C : Type) [CStarAlgebra C] : IsSemitopologicalSemiring C := inferInstance
private lemma topStar (C : Type) [CStarAlgebra C] : ContinuousStar C := inferInstance
private lemma topMul (C : Type) [CStarAlgebra C] : ContinuousMul C := inferInstance
local instance : IsSemitopologicalSemiring (Op D E) := semiTop (Op D E)
local instance : ContinuousStar (Op D E) := topStar (Op D E)
local instance : ContinuousMul (Op D E) := topMul (Op D E)

def jointAlg := (poolAlg D E).topologicalClosure

instance jointClosed : IsClosed (jointAlg D E : Set (Op D E)) :=
  StarSubalgebra.isClosed_topologicalClosure (poolAlg D E)

def unitVec : Hilb D E :=
  ((vacuum D.tr ⊗ₜ[ℂ] vacuum E.tr : D.tr.GNS ⊗[ℂ] E.tr.GNS) : Hilb D E)

def expectation : Op D E →L[ℂ] ℂ :=
  (innerSL ℂ (unitVec D E)).comp (ContinuousLinearMap.apply ℂ _ (unitVec D E))

theorem expectation_pure (a : D.A) (b : E.A) :
    expectation D E (pureOp D E a b) = D.tr a * E.tr b := by
  change ⟪unitVec D E, pureOp D E a b (unitVec D E)⟫_ℂ = _
  simp only [unitVec, pureOp, completedSpatial_coe, Completion.inner_coe, TensorProduct.mapL_tmul,
    TensorProduct.inner_tmul, left_vacuum]
  simp [vacuum, PositiveLinearMap.preGNS_inner_def]

theorem expectation_cyclic {x y : Op D E} (hx : x ∈ pool D E) (hy : y ∈ pool D E) :
    expectation D E (x*y) = expectation D E (y*x) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,b,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c,d,rfl⟩ := hy
      rw [pure_mul, pure_mul, expectation_pure, expectation_pure, D.cyclic a, E.cyclic b]
    | zero => simp
    | add y z _ _ h₁ h₂ => simp only [mul_add, add_mul, map_add, h₁, h₂]
    | smul c y _ h => simp only [mul_smul_comm, smul_mul_assoc, map_smul, h]
  | zero => simp
  | add x z _ _ h₁ h₂ => simp only [mul_add, add_mul, map_add, h₁, h₂]
  | smul c x _ h => simp only [mul_smul_comm, smul_mul_assoc, map_smul, h]

theorem joint_cyclic {x y : Op D E} (hx : x ∈ jointAlg D E) (hy : y ∈ jointAlg D E) :
    expectation D E (x*y) = expectation D E (y*x) := by
  change x ∈ closure (pool D E : Set _) at hx
  change y ∈ closure (pool D E : Set _) at hy
  refine closure_minimal (t := {a | expectation D E (a*y) = expectation D E (y*a)})
    ?_ (isClosed_eq (by fun_prop) (by fun_prop)) hx
  intro a ha
  refine closure_minimal (t := {b | expectation D E (a*b) = expectation D E (b*a)})
    ?_ (isClosed_eq (by fun_prop) (by fun_prop)) hy
  exact fun b hb => expectation_cyclic _ _ ha hb

local instance (priority := 2000) jointOrder : PartialOrder (jointAlg D E) :=
  CStarAlgebra.spectralOrder _
local instance jointStarOrder : StarOrderedRing (jointAlg D E) := CStarAlgebra.spectralOrderedRing (jointAlg D E)

def jointTrace : jointAlg D E →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ ((expectation D E).toLinearMap.comp (jointAlg D E).subtype.toLinearMap)
    (by
      intro x hx
      rw [StarOrderedRing.nonneg_iff] at hx
      induction hx using AddSubmonoid.closure_induction with
      | mem y hy =>
        obtain ⟨b, rfl⟩ := hy
        exact (ContinuousLinearMap.nonneg_iff_isPositive _).mp
          (star_mul_self_nonneg (b : Op D E)) |>.inner_nonneg_right (unitVec D E)
      | zero => simp
      | add x y _ _ hx hy => simpa only [map_add] using add_nonneg hx hy)

def joint : Model where
  A := jointAlg D E
  tr := jointTrace D E
  unit := by
    change expectation D E 1 = 1
    rw [← pure_one, expectation_pure, D.unit, E.unit, one_mul]
  cyclic x y := joint_cyclic _ _ x.property y.property


def left : D.A →⋆ₐ[ℂ] (D.joint E).A where
  toFun a := ⟨pureOp D E a 1, StarSubalgebra.le_topologicalClosure (poolAlg D E)
    (pure_mem D E a 1)⟩
  map_zero' := by
    apply Subtype.ext
    change pureOp D E 0 1 = 0
    simp only [pureOp, completedSpatial, map_zero, TensorProduct.mapL_zero_left]
  map_one' := Subtype.ext (pure_one D E)
  map_add' a b := by
    apply Subtype.ext
    change pureOp D E (a+b) 1 = pureOp D E a 1 + pureOp D E b 1
    simp only [pureOp, completedSpatial, map_add, TensorProduct.mapL_add_left]
  map_mul' a b := by
    apply Subtype.ext
    change pureOp D E (a*b) 1 = pureOp D E a 1 * pureOp D E b 1
    rw [pure_mul, one_mul]
  commutes' z := by
    apply Subtype.ext
    change pureOp D E (algebraMap ℂ D.A z) 1 = algebraMap ℂ (Op D E) z
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← pure_one D E]
    simp only [pureOp, completedSpatial, map_smul, TensorProduct.mapL_smul_left]
  map_star' a := by
    apply Subtype.ext
    change pureOp D E (star a) 1 = star (pureOp D E a 1)
    rw [pure_star, star_one]

def right : E.A →⋆ₐ[ℂ] (D.joint E).A where
  toFun a := ⟨pureOp D E 1 a, StarSubalgebra.le_topologicalClosure (poolAlg D E)
    (pure_mem D E 1 a)⟩
  map_zero' := by
    apply Subtype.ext
    change pureOp D E 1 0 = 0
    simp only [pureOp, completedSpatial, map_zero, TensorProduct.mapL_zero_right]
  map_one' := Subtype.ext (pure_one D E)
  map_add' a b := by
    apply Subtype.ext
    change pureOp D E 1 (a+b) = pureOp D E 1 a + pureOp D E 1 b
    simp only [pureOp, completedSpatial, map_add, TensorProduct.mapL_add_right]
  map_mul' a b := by
    apply Subtype.ext
    change pureOp D E 1 (a*b) = pureOp D E 1 a * pureOp D E 1 b
    rw [pure_mul, one_mul]
  commutes' z := by
    apply Subtype.ext
    change pureOp D E 1 (algebraMap ℂ E.A z) = algebraMap ℂ (Op D E) z
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← pure_one D E]
    simp only [pureOp, completedSpatial, map_smul, TensorProduct.mapL_smul_right]
  map_star' a := by
    apply Subtype.ext
    change pureOp D E 1 (star a) = star (pureOp D E 1 a)
    rw [pure_star, star_one]

theorem left_right (a : D.A) (b : E.A) :
    Commute (D.left E a) (D.right E b) := by
  apply Subtype.ext
  change pureOp D E a 1 * pureOp D E 1 b = pureOp D E 1 b * pureOp D E a 1
  rw [pure_mul, pure_mul, one_mul, mul_one, one_mul, mul_one]

theorem tr_pair (a : D.A) (b : E.A) :
    (D.joint E).tr (D.left E a * D.right E b) = D.tr a * E.tr b := by
  change expectation D E (pureOp D E a 1 * pureOp D E 1 b) = _
  rw [pure_mul, mul_one, one_mul, expectation_pure]

theorem tr_left (a : D.A) : (D.joint E).tr (D.left E a) = D.tr a := by
  simpa only [map_one, mul_one, E.unit] using D.tr_pair E a 1

theorem tr_right (b : E.A) : (D.joint E).tr (D.right E b) = E.tr b := by
  simpa only [map_one, one_mul, D.unit] using D.tr_pair E 1 b

end Model
end SynchronousBinary.Tsirelson.Threshold
