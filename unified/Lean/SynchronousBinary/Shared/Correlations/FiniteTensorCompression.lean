import SynchronousBinary.Shared.Correlations.FiniteProjectionCompression
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! Simultaneous finite-dimensional projection models for finitely many algebraic tensor vectors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
open scoped TensorProduct InnerProductSpace
variable {I J L H K : Type*} [Fintype I] [Fintype J] [Fintype L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem tensor_inclusion_trans (U V : Submodule ℂ H) (W Z : Submodule ℂ K)
    (hUV : U ≤ V) (hWZ : W ≤ Z) (x : U ⊗[ℂ] W) :
    TensorProduct.mapIncl V Z
      (TensorProduct.map (Submodule.inclusion hUV) (Submodule.inclusion hWZ) x) =
      TensorProduct.mapIncl U W x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => rfl

theorem tensor_projection_agreement (U V : Submodule ℂ H) (W Z : Submodule ℂ K)
    (hUV : U ≤ V) (hWZ : W ≤ Z)
    (P : H →L[ℂ] H) (R : K →L[ℂ] K) (Q : V →L[ℂ] V) (S : Z →L[ℂ] Z)
    (hQ : ∀ x : U, (Q ⟨x, hUV x.property⟩ : H) = P x)
    (hS : ∀ y : W, (S ⟨y, hWZ y.property⟩ : K) = R y) (x : U ⊗[ℂ] W) :
    TensorProduct.mapIncl V Z
      (TensorProduct.mapL Q S (TensorProduct.map (Submodule.inclusion hUV)
        (Submodule.inclusion hWZ) x)) =
      TensorProduct.mapL P R (TensorProduct.mapIncl U W x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    change ((Q ⟨x, hUV x.property⟩ : H) ⊗ₜ[ℂ] (S ⟨y, hWZ y.property⟩ : K)) = P x ⊗ₜ[ℂ] R y
    rw [hQ, hS]

theorem exists_finite_tensor_projection_model
    (P : I → H →L[ℂ] H) (hP : ∀ i, IsStarProjection (P i))
    (R : J → K →L[ℂ] K) (hR : ∀ j, IsStarProjection (R j))
    (ξ : L → H ⊗[ℂ] K) :
    ∃ (V : Submodule ℂ H) (W : Submodule ℂ K),
      FiniteDimensional ℂ V ∧ FiniteDimensional ℂ W ∧
      ∃ (Q : I → V →L[ℂ] V) (S : J → W →L[ℂ] W) (η : L → V ⊗[ℂ] W),
        (∀ i, (Q i).IsSymmetricProjection) ∧ (∀ j, (S j).IsSymmetricProjection) ∧
        (∀ l, ‖η l‖ = ‖ξ l‖) ∧
        ∀ (i : Option I) (j : Option J) l,
          inner ℂ (TensorProduct.mapL (Option.elim' 1 Q i) (Option.elim' 1 S j) (η l)) (η l) =
          inner ℂ (TensorProduct.mapL (Option.elim' 1 P i) (Option.elim' 1 R j) (ξ l)) (ξ l) := by
  obtain ⟨U, Z, hU, hZ, hξ⟩ := TensorProduct.exists_finite_submodule_of_setFinite
    (Set.range ξ) (Set.finite_range ξ)
  letI := hU
  letI := hZ
  have hx (l : L) : ξ l ∈ LinearMap.range (TensorProduct.mapIncl U Z) := hξ ⟨l, rfl⟩
  choose x hx using hx
  obtain ⟨V, hV, hUV, Q, hQ, hQa⟩ := exists_finite_projection_compression P hP U
  obtain ⟨W, hW, hZW, S, hS, hSa⟩ := exists_finite_projection_compression R hR Z
  let η : L → V ⊗[ℂ] W := fun l =>
    TensorProduct.map (Submodule.inclusion hUV) (Submodule.inclusion hZW) (x l)
  have he (l : L) : TensorProduct.mapIncl V W (η l) = ξ l := by
    rw [tensor_inclusion_trans, hx]
  refine ⟨V, W, hV, hW, Q, S, η, hQ, hS, ?_, ?_⟩
  · intro l
    rw [← he l]
    exact ((TensorProduct.mapInclIsometry V W).norm_map (η l)).symm
  · intro i j l
    rw [← TensorProduct.inner_mapIncl_mapIncl V W, he]
    have hQa' : ∀ u : U, (Option.elim' 1 Q i ⟨u, hUV u.property⟩ : H) = Option.elim' 1 P i u := by
      cases i with
      | none => intro u; rfl
      | some i => exact hQa i
    have hSa' : ∀ z : Z, (Option.elim' 1 S j ⟨z, hZW z.property⟩ : K) = Option.elim' 1 R j z := by
      cases j with
      | none => intro z; rfl
      | some j => exact hSa j
    rw [tensor_projection_agreement U V Z W hUV hZW _ _ _ _ hQa' hSa', hx]

end SynchronousBinary.GrowthAnalysis
