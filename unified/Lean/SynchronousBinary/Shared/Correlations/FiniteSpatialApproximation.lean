import SynchronousBinary.Shared.Correlations.CompletionUnitVectors
import SynchronousBinary.Shared.Correlations.FiniteTensorCompression
import SynchronousBinary.Shared.Correlations.CompletedSpatialTensor

/-! Approximation of completed spatial vector moments by finite-dimensional projection models. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
open UniformSpace
open scoped TensorProduct InnerProductSpace

lemma exists_algebraic_unit_moment_approximation {D F : Type*} [Fintype D]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : D → Completion F →L[ℂ] Completion F)
    (ξ : Completion F) (hξ : ‖ξ‖ = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : F, ‖x‖ = 1 ∧ ∀ d,
      |(inner ℂ (T d (x : Completion F)) (x : Completion F)).re -
        (inner ℂ (T d ξ) ξ).re| < ε := by
  let f : Completion F → D → ℝ := fun x d => (inner ℂ (T d x) x).re
  have hf : Continuous f := by fun_prop
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hf.continuousAt ε hε
  obtain ⟨x, hx, hdist⟩ := exists_unit_vector_near_completion ξ hξ δ hδ
  refine ⟨x, hx, fun d => ?_⟩
  have hb := hd hdist
  have hh := (dist_le_pi_dist (f (x : Completion F)) (f ξ) d).trans_lt hb
  simpa only [f, dist_eq_norm, Real.norm_eq_abs] using hh

theorem exists_finite_spatial_projection_approximation
    {I J L H K : Type*} [Fintype I] [Fintype J] [Fintype L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (P : I → H →L[ℂ] H) (hP : ∀ i, IsStarProjection (P i))
    (R : J → K →L[ℂ] K) (hR : ∀ j, IsStarProjection (R j))
    (ξ : L → CompletedTensor (H := H) (K := K)) (hξ : ∀ l, ‖ξ l‖ = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Submodule ℂ H) (W : Submodule ℂ K),
      FiniteDimensional ℂ V ∧ FiniteDimensional ℂ W ∧
      ∃ (Q : I → V →L[ℂ] V) (S : J → W →L[ℂ] W) (η : L → V ⊗[ℂ] W),
        (∀ i, (Q i).IsSymmetricProjection) ∧ (∀ j, (S j).IsSymmetricProjection) ∧
        (∀ l, ‖η l‖ = 1) ∧
        ∀ (i : Option I) (j : Option J) l,
          |(inner ℂ (TensorProduct.mapL (Option.elim' 1 Q i) (Option.elim' 1 S j) (η l)) (η l)).re -
            (inner ℂ (completedSpatial (Option.elim' 1 P i) (Option.elim' 1 R j) (ξ l)) (ξ l)).re| < ε := by
  let T : Option I × Option J → CompletedTensor (H := H) (K := K) →L[ℂ]
      CompletedTensor (H := H) (K := K) := fun ij =>
    completedSpatial (Option.elim' 1 P ij.1) (Option.elim' 1 R ij.2)
  have hx (l : L) := exists_algebraic_unit_moment_approximation T (ξ l) (hξ l) ε hε
  choose x hxnorm hx using hx
  obtain ⟨V, W, hV, hW, Q, S, η, hQ, hS, hnorm, he⟩ :=
    exists_finite_tensor_projection_model P hP R hR x
  refine ⟨V, W, hV, hW, Q, S, η, hQ, hS, fun l => (hnorm l).trans (hxnorm l), ?_⟩
  intro i j l
  rw [he]
  simpa only [T, completedSpatial_coe, Completion.inner_coe] using hx l (i,j)

end SynchronousBinary.GrowthAnalysis
