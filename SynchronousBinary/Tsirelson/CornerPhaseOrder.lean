import SynchronousBinary.Tsirelson.ResponseCorner
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Monotonicity of ordered eigenvalues in finite dimension. A vector can
be chosen orthogonal to the first i eigenvectors of one operator and to
the last n-i-1 eigenvectors of the other. Their quadratic forms on this
vector compare the two i-th eigenvalues. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open MatrixAnalysis Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

section Symmetric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ} (hn : finrank ℂ E = n) {T S : E →ₗ[ℂ] E}

private theorem quadratic_eval (h : T.IsSymmetric) (v : E) :
    (inner ℂ v (T v)).re = ∑ j, h.eigenvalues hn j *
      ‖inner ℂ (h.eigenvectorBasis hn j) v‖^2 := by
  rw [← (h.eigenvectorBasis hn).sum_inner_mul_inner,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← h _ v,h.apply_eigenvectorBasis hn j,inner_smul_real_left,mul_smul_comm,
    Complex.smul_re,smul_eq_mul]
  congr 1
  rw [← inner_conj_symm v _,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem ordered_eigenvalues_le (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (h : ∀ v, (inner ℂ v (T v)).re ≤ (inner ℂ v (S v)).re) (i : Fin n) :
    hT.eigenvalues hn i ≤ hS.eigenvalues hn i := by
  let L : E →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi fun j =>
    if i < j then (innerSL ℂ (hT.eigenvectorBasis hn j)).toLinearMap
    else if j < i then (innerSL ℂ (hS.eigenvectorBasis hn j)).toLinearMap else 0
  have hn' : finrank ℂ E = finrank ℂ (Fin n → ℂ) := by simp [hn]
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro e
    obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hn').mp
      (LinearMap.ker_eq_bot.mp e) (fun _ => 1)
    have hi := congrFun hv i
    simp [L] at hi
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hl := LinearMap.mem_ker.mp hv
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hv0))
  calc
    _ = hT.eigenvalues hn i * ∑ j, ‖inner ℂ (hT.eigenvectorBasis hn j) v‖^2 := by
      rw [(hT.eigenvectorBasis hn).sum_sq_norm_inner_right]
    _ ≤ (inner ℂ v (T v)).re := by
      rw [quadratic_eval hn hT,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rcases le_or_gt j i with e|e
      · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn e) (sq_nonneg _)
      · have hz : inner ℂ (hT.eigenvectorBasis hn j) v = 0 := by
          simpa only [L,LinearMap.pi_apply,if_pos e] using! congrFun hl j
        simp [hz]
    _ ≤ (inner ℂ v (S v)).re := h v
    _ ≤ hS.eigenvalues hn i * ∑ j, ‖inner ℂ (hS.eigenvectorBasis hn j) v‖^2 := by
      rw [quadratic_eval hn hS,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rcases le_or_gt i j with e|e
      · exact mul_le_mul_of_nonneg_right (hS.eigenvalues_antitone hn e) (sq_nonneg _)
      · have hz : inner ℂ (hS.eigenvectorBasis hn j) v = 0 := by
          simpa only [L,LinearMap.pi_apply,if_neg (not_lt.mpr e.le),if_pos e] using! congrFun hl j
        simp [hz]
    _ = _ := by rw [(hS.eigenvectorBasis hn).sum_sq_norm_inner_right]

end Symmetric

theorem matrix_eigenvalues_le {d : ℕ} {A B : CMatrix d} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (h : A ≤ B) (i : Fin d) : hA.eigenvalues i ≤ hB.eigenvalues i := by
  refine ordered_eigenvalues_le finrank_euclideanSpace
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB) ?_
    ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)
  intro x
  have hpos := Matrix.isPositive_toEuclideanLin_iff.mpr
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h))
  have hx := hpos.inner_nonneg_right x
  rw [map_sub,LinearMap.sub_apply,inner_sub_right] at hx
  exact sub_nonneg.mp (Complex.nonneg_iff.mp hx).1

end SynchronousBinary.Tsirelson.Response
