import SynchronousBinary.Tsirelson.DualUnits
import SynchronousBinary.Tsirelson.DualNorm

/-! §16.3. In the amplified source the diagonal perturbation has the
required partial trace, norm, law and both Taylor coefficients. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open Response Filter

open MatrixAnalysis AppendixB
variable {A V : Type*} [CStarAlgebra A] [CStarAlgebra V]
  (q : V ≃⋆ₐ[ℂ] Physical A)

def basisUnits (i j : Ix) : V := q.symm (Matrix.single i j 1)

theorem basis_units : Rigid.MatrixUnits (n := 2) (basisUnits q) := by
  constructor
  · intro i j k l
    unfold basisUnits
    rw [← map_mul]
    split_ifs with h
    · subst k
      simp [Matrix.single_mul_single_same]
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ h, map_zero]
  · intro i j
    unfold basisUnits
    rw [← map_star]
    apply congrArg q.symm
    ext a b
    simp [Matrix.star_apply, Matrix.single, and_comm, apply_ite star]
  · rw [show (∑ i, basisUnits q i i) =
        q.symm (∑ i, Matrix.single i i (1:A)) from (map_sum _ _ _).symm,
      Matrix.sum_single_one,map_one]

def repeatBlock (x : A) := q.symm (Matrix.diagonal fun _ => x)

theorem units_entry (Y : V) (i j : Ix) :
    units (basisUnits q) Y i j = repeatBlock q (q Y i j) := by
  apply (show Function.Injective q from q.injective)
  rw [units_apply,repeatBlock,map_sum,q.apply_symm_apply]
  simp only [map_mul,basisUnits,q.apply_symm_apply,Matrix.single_mul_mul_single,
    one_mul,mul_one,Matrix.sum_single_eq_diagonal]

theorem repeat_mul (x y : A) : repeatBlock q x * repeatBlock q y = repeatBlock q (x*y) := by
  simp only [repeatBlock,← map_mul,Matrix.diagonal_mul_diagonal]

def diagonalSource (D : Ix → A) := q.symm (Matrix.diagonal D)

theorem source_sa {D : Ix → A} (hD : ∀ i, IsSelfAdjoint (D i)) :
    IsSelfAdjoint (diagonalSource q D) := by
  apply IsSelfAdjoint.map _ q.symm
  unfold IsSelfAdjoint
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.star_apply, (hD _).star_eq]
  · simp [Matrix.star_apply,Matrix.diagonal_apply_ne _ h,Matrix.diagonal_apply_ne _ (Ne.symm h)]

theorem source_zero {D : Ix → A} (hs : (∑ i, D i) = 0) :
    (∑ i, units (basisUnits q) (diagonalSource q D) i i) = 0 := by
  apply (show Function.Injective q from q.injective)
  simp only [map_sum,units_entry,repeatBlock,q.apply_symm_apply,diagonalSource,
    Matrix.diagonal_apply_eq,map_zero]
  ext i j
  rw [Matrix.sum_apply]
  by_cases h : i=j
  · subst j
    simpa using hs
  · simp [Matrix.diagonal_apply_ne _ h]

variable [PartialOrder A] [PartialOrder V] (τ : A →ₚ[ℂ] ℂ) (θ : V →ₚ[ℂ] ℂ)
  (hq : Decomposition q.toStarAlgHom θ τ.toLinearMap)
include hq

theorem repeat_trace (x : A) : (θ (repeatBlock q x)).re = (τ x).re := by
  apply mul_left_cancel₀ (by norm_num : (5:ℝ) ≠ 0)
  rw [hq]
  change (∑ i : Ix, (τ (q (repeatBlock q x) i i)).re) = _
  simp [repeatBlock,Ix]

theorem source_mixture (D : Ix → A) : Mixture τ θ D (diagonalSource q D) := by
  intro k
  rw [hq]
  change (∑ i : Ix, (τ (q ((diagonalSource q D)^k) i i)).re) = _
  simp only [map_pow,diagonalSource,q.apply_symm_apply,Matrix.diagonal_pow,Matrix.diagonal_apply_eq,Pi.pow_apply]

theorem source_slope (p : Rank) (Z : Ix → A) (κ : Ix → ℝ) :
    slope p κ θ (units (basisUnits q) (diagonalSource q (blocks p Z))) =
      initial p τ Z κ := by
  simp only [slope,units_entry,repeat_trace q τ θ hq,diagonalSource,q.apply_symm_apply,
    Matrix.diagonal_apply_eq,initial]

theorem source_curvature (p : Rank) (Z : Ix → A) (F : EntryForm) :
    amplified F θ.toLinearMap (units (basisUnits q) (diagonalSource q (blocks p Z))) =
      second p τ Z F := by
  change curvature F θ _ = _
  simp only [curvature,units_entry,repeat_mul,repeat_trace q τ θ hq,diagonalSource,
    q.apply_symm_apply,second]

end SynchronousBinary.Tsirelson.Dual.Clusters
