import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Trace

/-! Orthogonal projections in finite coordinate spaces, including
their ranks, coordinate support, and intertwining relations. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn.FlagRank
open Matrix
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {I R : Type} [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R]

def proj (S : Submodule ℂ (EuclideanSpace ℂ I)) : Matrix I I ℂ :=
  (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)).symm S.starProjection

lemma proj_isProjection (S : Submodule ℂ (EuclideanSpace ℂ I)) :
    IsStarProjection (proj S) :=
  (isStarProjection_starProjection (U := S)).map (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)).symm

lemma proj_trace (S : Submodule ℂ (EuclideanSpace ℂ I)) :
    (proj S).trace = (Module.finrank ℂ S : ℂ) := by
  have hp : LinearMap.IsProj S S.starProjection.toLinearMap :=
    ⟨S.starProjection_apply_mem,fun _ hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  exact (LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun I ℂ).toBasis
    S.starProjection.toLinearMap).symm.trans hp.trace

lemma proj_apply (S : Submodule ℂ (EuclideanSpace ℂ I)) (x : EuclideanSpace ℂ I) :
    Matrix.toEuclideanLin (proj S) x = S.starProjection x :=
  congrArg (fun f : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I => f x)
    ((Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)).apply_symm_apply S.starProjection)

lemma proj_preserves (U : Matrix R I ℂ) (S : Submodule ℂ (EuclideanSpace ℂ I))
    (W : Submodule ℂ (EuclideanSpace ℂ R)) (h : ∀ x ∈ S, Matrix.toEuclideanLin U x ∈ W) :
    proj W * (U * proj S) = U * proj S := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun x => ?_
  simp only [Matrix.toEuclideanLin,Matrix.toLpLin_mul_same,LinearMap.comp_apply]
  rw [proj_apply,proj_apply]
  exact Submodule.starProjection_eq_self_iff.mpr (h _ (S.starProjection_apply_mem _))

lemma proj_row (S : Submodule ℂ (EuclideanSpace ℂ I)) (i : I)
    (h : ∀ x ∈ S, x i = 0) (j : I) : proj S i j = 0 := by
  have he := h _ (S.starProjection_apply_mem (WithLp.toLp 2 (Pi.single j 1)))
  rw [← proj_apply] at he
  change ((proj S) *ᵥ Pi.single j 1) i = 0 at he
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using he

lemma proj_col (S : Submodule ℂ (EuclideanSpace ℂ I)) (i : I)
    (h : ∀ x ∈ S, x i = 0) (j : I) : proj S j i = 0 := by
  rw [← (proj_isProjection S).isSelfAdjoint.star_eq,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply,proj_row S i h,star_zero]

end SynchronousBinary.Tsirelson.Weighted.Horn.FlagRank
