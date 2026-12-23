/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Analysis/MatrixProjectionSubrank.lean
   Reuses the already ported eigenvalue lemma from MatrixProjectionFrames. -/
import SynchronousBinary.Matrix.Projections.MatrixProjectionFrames
import Mathlib.Analysis.CStarAlgebra.Projection

namespace SynchronousBinary.MatrixAnalysis
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def matrixBasisProjection (U : Matrix.unitaryGroup ι ℂ) (S : Finset ι) : Matrix ι ι ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (Matrix.diagonal (fun i => if i ∈ S then 1 else 0))

theorem matrixBasisProjection_isStarProjection (U : Matrix.unitaryGroup ι ℂ) (S : Finset ι) :
    IsStarProjection (matrixBasisProjection U S) := by
  apply IsStarProjection.map _ (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U)
  constructor
  · show Matrix.diagonal (fun i => if i ∈ S then (1 : ℂ) else 0) * _ = _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp_all
  · show (Matrix.diagonal (fun i => if i ∈ S then (1 : ℂ) else 0))ᴴ = _
    simp only [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    split_ifs <;> simp_all

theorem matrixBasisProjection_rank (U : Matrix.unitaryGroup ι ℂ) (S : Finset ι) :
    (matrixBasisProjection U S).rank = S.card := by
  classical
  rw [matrixBasisProjection, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
  simp [-isUnit_iff_ne_zero, -Unitary.coe_star, Matrix.rank_diagonal,
    Fintype.card_subtype]

theorem exists_matrixSubprojection_rank {P : Matrix ι ι ℂ} (hP : IsStarProjection P)
    (n : Nat) (hn : n ≤ P.rank) :
    ∃ Q : Matrix ι ι ℂ, IsStarProjection Q ∧ Q ≤ P ∧ Q.rank = n := by
  classical
  let H := hP.isSelfAdjoint.isHermitian
  let S : Finset ι := Finset.univ.filter (fun i => H.eigenvalues i ≠ 0)
  have hS : S.card = P.rank := by
    rw [H.rank_eq_card_non_zero_eigs]
    simp [S, Fintype.card_subtype]
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (hS.symm ▸ hn)
  let Q := matrixBasisProjection H.eigenvectorUnitary T
  have hQ := matrixBasisProjection_isStarProjection H.eigenvectorUnitary T
  refine ⟨Q, hQ, (hQ.le_iff_mul_eq_left hP).mpr ?_, (matrixBasisProjection_rank _ T).trans hT⟩
  change matrixBasisProjection H.eigenvectorUnitary T * P = _
  conv_lhs => rhs; rw [H.spectral_theorem]
  rw [matrixBasisProjection, ← map_mul]
  congr 1
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i ∈ T
  · have hnz : H.eigenvalues i ≠ 0 := (Finset.mem_filter.mp (hTS hi)).2
    have hone : H.eigenvalues i = 1 := (matrixProjection_eigenvalues_mem hP i).resolve_left hnz
    simp [hi, hone]
  · simp [hi]

end SynchronousBinary.MatrixAnalysis
