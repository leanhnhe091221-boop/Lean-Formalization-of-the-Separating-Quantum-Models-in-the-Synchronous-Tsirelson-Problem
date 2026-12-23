import SynchronousBinary.Four.Growth.GrowthTraceSpatial
import SynchronousBinary.Shared.Correlations.SpatialFunctionalExtension

/-! Norm-preserving extension of the specified tracial moments to spatial operators. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
variable {N : ℕ}
open FourWordSpan Filter Topology TracialGNS
open scoped ComplexOrder
variable {I A : Type*} [Fintype I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1)
  (htr : ∀ a b, τ (a*b) = τ (b*a))
  (hfaith : ∀ a, τ (star a*a) = 0 → a = 0)
  (P : Fin N → A) (hP : ∀ i, IsSelfAdjoint (P i))
  (hg : Tendsto (fun n : ℕ => (Module.finrank ℂ (wordSpace (K := ℂ) P n) : ℝ)^
    ((1 : ℝ)/n)) atTop (𝓝 1))

include hτ hfaith hP hg in
/-- All prescribed finite tracial moments are simultaneously interpolated. -/
theorem exists_spatial_trace_interpolation
    (m : ℕ) (hm : 0 < m) (a : I → A) (ha : ∀ j, a j ∈ wordSpace (K := ℂ) P m)
    (b : I → A) :
    ∃ φ : (CompletedTensor (H := τ.GNS) (K := τ.GNS) →L[ℂ]
        CompletedTensor (H := τ.GNS) (K := τ.GNS)) →L[ℂ] ℂ,
      (∀ X, ‖φ X‖ ≤ ‖X‖) ∧ ∀ j, φ (completedSpatial (τ.gnsStarAlgHom (a j))
        (rightRepresentation τ htr (MulOpposite.op (b j)))) = τ (a j*b j) := by
  have hb : ∀ z : I → ℂ, ‖∑ j, z j * τ (a j*b j)‖ ≤
      ‖∑ j, z j • completedSpatial (τ.gnsStarAlgHom (a j))
        (rightRepresentation τ htr (MulOpposite.op (b j)))‖ := by
    intro z
    have h := trace_sum_norm_le_spatial τ hτ htr hfaith P hP hg m hm
      (fun j => z j • a j) (fun j => (wordSpace (K := ℂ) P m).smul_mem _ (ha j)) b
    simpa only [smul_mul_assoc, map_smul, smul_eq_mul,
      completedSpatial, TensorProduct.mapL_smul_left, map_smul] using h
  obtain ⟨φ, hφ, he⟩ := exists_contracting_interpolation
    (fun j => completedSpatial (τ.gnsStarAlgHom (a j))
      (rightRepresentation τ htr (MulOpposite.op (b j)))) (fun j => τ (a j*b j)) hb
  exact ⟨φ, fun X => (φ.le_opNorm X).trans (by simpa using mul_le_mul_of_nonneg_right hφ (norm_nonneg X)), he⟩

include hτ hfaith hP hg in
/-- Including the unit gives a normalized contractive extension. -/
theorem exists_normalized_spatial_trace_extension
    (m : ℕ) (hm : 0 < m) (a : I → A) (ha : ∀ j, a j ∈ wordSpace (K := ℂ) P m)
    (b : I → A) :
    ∃ φ : (CompletedTensor (H := τ.GNS) (K := τ.GNS) →L[ℂ]
        CompletedTensor (H := τ.GNS) (K := τ.GNS)) →L[ℂ] ℂ,
      (∀ X, ‖φ X‖ ≤ ‖X‖) ∧ φ 1 = 1 ∧ ∀ j, φ (completedSpatial (τ.gnsStarAlgHom (a j))
        (rightRepresentation τ htr (MulOpposite.op (b j)))) = τ (a j*b j) := by
  let a' : Option I → A := Option.elim' 1 a
  let b' : Option I → A := Option.elim' 1 b
  have ha' (j : Option I) : a' j ∈ wordSpace (K := ℂ) P m := by
    cases j with
    | none => exact Submodule.subset_span ⟨[], Nat.zero_le m, by simp [a', wordValue]⟩
    | some j => exact ha j
  obtain ⟨φ, hφ, he⟩ := exists_spatial_trace_interpolation τ hτ htr hfaith P hP hg m hm a' ha' b'
  refine ⟨φ, hφ, ?_, fun j => he (some j)⟩
  simpa only [a', b', Option.elim'_none, MulOpposite.op_one, map_one,
    completedSpatial_one, one_mul, hτ] using he none

end SynchronousBinary.GrowthAnalysis
