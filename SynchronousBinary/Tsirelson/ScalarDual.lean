import SynchronousBinary.Tsirelson.ScalarIndices
import SynchronousBinary.Tsirelson.ScalarCut

/-! ## Reindexing and exchanging the two corners of a transfer -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
open _root_.SynchronousBinary.Tsirelson.Word
open Six.Front.DoubleLimit (U flatU flatU_atTop)
open Finset hiding offDiag
set_option synthInstance.maxHeartbeats 180000
variable {I J : Type} [Fintype I] [Fintype J] {C : Model → Prop}

variable {κ : ℝ}

theorem indexed_blockScore {N : Model} (P : Matrix I I N.A) (E : I ≃ J)
    (M R : J → J → ℝ) (f : J → ℝ) :
    blockScore N.real (Matrix.reindex E E P) M R f =
    blockScore N.real P (fun i j => M (E i) (E j)) (fun i j => R (E i) (E j))
      (fun i => f (E i)) := by
  unfold blockScore
  rw [← E.sum_comp]
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,E.symm_apply_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [← E.sum_comp]
  simp only [E.symm_apply_apply]

theorem Transfer.reindex {M R : J → J → ℝ}
    (tr : Transfer C κ M R) (E : I ≃ J) :
    Transfer C κ (fun i j => M (E i) (E j)) (fun i j => R (E i) (E j)) := by
  intro N hn P hp ℓ
  obtain ⟨D,Q,q,le⟩ := tr N hn _ (reindex_projection E _ hp.1 _ hp.2) (fun j => ℓ (E.symm j))
  refine ⟨D,Matrix.reindex E.symm E.symm Q,reindex_projection E.symm Q q.1 _ q.2,?_⟩
  change blockScore (ofMatrix D).real (Matrix.reindex E.symm E.symm Q) _ _ _ ≤ _
  rw [indexed_blockScore (N:=ofMatrix D)]
  rw [indexed_blockScore (N:=N)] at le
  simp only [E.symm_apply_apply] at le
  simp only [E.apply_symm_apply]
  exact le

variable [DecidableEq I]

theorem Swapped.score {N T : Model} {P : Matrix I I N.A} {Q : Matrix I I T.A}
    (h : Swapped (N:=N) (T:=T) κ P Q) (D : I → ℝ) (M R : I → I → ℝ) (f : I → ℝ) :
    blockScore T.real Q (replaceDiag D R) (offDiag M) (fun i => f i / κ) =
      blockScore N.real P (replaceDiag D M) (offDiag R) f / κ^3 := by
  unfold blockScore
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [h.1,add_div,sum_div]
  congr 1
  · simp only [div_eq_mul_inv,← inv_pow]; ring
  · refine sum_congr rfl fun j _ => ?_
    by_cases e : i = j
    · subst j
      simp only [replaceDiag,offDiag,if_true,zero_mul,add_zero,h.2.1]
      ring
    · simp only [replaceDiag,offDiag,if_neg e,h.2.1,h.2.2]
      ring

theorem Transfer.flip {D : I → ℝ} {M R : I → I → ℝ} (corners : HasCorners C)
    (amp : HasAmplifications C) (o : I) (hk : 0 < κ)
    (tr : Transfer C κ⁻¹ (replaceDiag D M) (offDiag R)) :
    Transfer C κ (replaceDiag D R) (offDiag M) := by
  intro N hn P hp ℓ
  obtain ⟨T,Q,t,q,swap⟩ := reciprocal corners amp hn o P hp hk
  obtain ⟨X,Y,hy,le⟩ := tr T t Q q (fun i => ℓ i / κ)
  have hU : (U : Filter ℕ) ≤ Filter.atTop := Nat.hyperfilter_le_atTop
  obtain ⟨_,Z,⟨W,rfl⟩,z,back⟩ := reciprocal (matrix_corners hU) (matrix_amplifications hU)
    (show Matricial U (ofMatrix X) from ⟨X,rfl⟩) o Y hy (inv_pos.mpr hk)
  rw [inv_inv] at z
  refine ⟨W,Z,z,?_⟩
  have a := swap.score D R M ℓ
  have b := back.score D M R (fun i => ℓ i / κ)
  simp only [div_inv_eq_mul,div_mul_cancel₀ _ hk.ne',inv_pow] at b
  change blockScore (ofMatrix W).real _ _ _ _ ≤ _
  rw [b]
  exact (mul_le_mul_of_nonneg_right (le.trans_eq a) (pow_pos hk 3).le).trans_eq
    (div_mul_cancel₀ _ (pow_pos hk 3).ne')

end SynchronousBinary.Tsirelson.ScalarTrace
