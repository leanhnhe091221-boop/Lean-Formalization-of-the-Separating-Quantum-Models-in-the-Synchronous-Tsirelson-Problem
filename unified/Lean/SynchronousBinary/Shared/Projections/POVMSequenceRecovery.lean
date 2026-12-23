import SynchronousBinary.Shared.Analysis.ScaledPOVMRounding
import SynchronousBinary.Matrix.Spectral.MatrixMomentTopology
import Mathlib.Topology.Sequences

/-! Recovering matrix projections from limits of paired positive effects. -/
noncomputable section
namespace SynchronousBinary
open Matrix MatrixAnalysis Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I]

lemma nonnegative_tendsto_zero_of_sq {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : Tendsto (fun n => f n^2) atTop (nhds 0)) : Tendsto f atTop (nhds 0) := by
  simpa only [Real.sqrt_sq (hf _),Real.sqrt_zero] using h.sqrt

lemma paired_povm_recovery_sequence (d : ℕ → ℕ) (hd : ∀ n, 0<d n)
    (A : ∀ n, I × Bool → CMatrix (d n)) (hA : ∀ n u, 0 ≤ A n u)
    (hs : ∀ n, ∑ u, A n u=1) (m : Moments (I × Bool))
    (hm : ∀ u v, Tendsto (fun n => matrixMoments (A n) u v) atTop (nhds (m u v)))
    (c : ℝ) (hc : 0<c)
    (horth : ∀ i, m (i,true) (i,false)=0)
    (hvar : ∀ i, m (i,true) (i,true)+2*m (i,true) (i,false)+m (i,false) (i,false)-
      2*c*((∑ v, m (i,true) v)+(∑ v, m (i,false) v))+c^2=0) :
    ∃ E : ∀ n, I → CMatrix (d n), (∀ n i, IsStarProjection (E n i)) ∧
      ∀ i j, Tendsto (fun n => matrixMoments (E n) i j) atTop
        (nhds (c⁻¹^2*m (i,true) (j,true))) := by
  let X := fun n i => ((c⁻¹:ℝ):ℂ) • A n (i,true)
  let E := fun n i => matrixHalfProjection (X n i)
  have hE (n : ℕ) (i : I) : IsStarProjection (E n i) := matrixHalfProjection_isStarProjection _
  have hX (n : ℕ) (i : I) : 0 ≤ X n i := positive_real_smul (hA n (i,true)) (inv_nonneg.mpr hc.le)
  have hA1 (n : ℕ) (u : I × Bool) : A n u ≤ 1 := matrix_povm_component_le_one (A n) (hA n) (hs n) u
  have hrow (u : I × Bool) : Tendsto (fun n => (A n u).trace.re/(d n:ℝ)) atTop
      (nhds (∑ v, m u v)) := by
    have h := tendsto_finsetSum Finset.univ (fun v _ => hm u v)
    convert h using 1
    funext n
    exact (matrix_povm_row_sum (A n) (hs n) u).symm
  have hsum (i : I) : Tendsto
      (fun n => rectHSNorm (d n) (A n (i,true)+A n (i,false)-(c:ℂ) • 1)) atTop (nhds 0) := by
    apply nonnegative_tendsto_zero_of_sq (fun n => rectHSNorm_nonneg _ _)
    have h := (((hm (i,true) (i,true)).add ((hm (i,true) (i,false)).const_mul 2)).add
      (hm (i,false) (i,false))).sub (((hrow (i,true)).add (hrow (i,false))).const_mul (2*c))
    have h' := h.add_const (c^2)
    rw [hvar i] at h'
    convert h' using 1
    funext n
    exact normalized_pair_sum_variance (hd n) (hA n (i,true)).isSelfAdjoint (hA n (i,false)).isSelfAdjoint c
  have hprod (i : I) : Tendsto
      (fun n => rectHSNorm (d n) (A n (i,true)*A n (i,false))) atTop (nhds 0) := by
    apply nonnegative_tendsto_zero_of_sq (fun n => rectHSNorm_nonneg _ _)
    apply squeeze_zero (fun n => sq_nonneg _) (fun n =>
      positive_contractions_product_hs_sq (d n) (hA n (i,true)) (hA1 n (i,true))
        (hA n (i,false)) (hA1 n (i,false)))
    simpa only [matrixMoments,horth i] using hm (i,true) (i,false)
  have herr (i : I) : Tendsto (fun n => rectHSNorm (d n) (E n i-X n i)) atTop (nhds 0) := by
    apply squeeze_zero (fun n => rectHSNorm_nonneg _ _) (fun n => ?_)
      (show Tendsto (fun n => 2*c⁻¹^2*(rectHSNorm (d n)
        (A n (i,true)+A n (i,false)-(c:ℂ) • 1)+rectHSNorm (d n) (A n (i,true)*A n (i,false))))
        atTop (nhds 0) from by simpa only [zero_add,mul_zero] using ((hsum i).add (hprod i)).const_mul (2*c⁻¹^2))
    simpa only [inv_inv] using scaled_pair_projection_error (d n)
      (hA n (i,true)) (hA1 n (i,true)) c⁻¹ (inv_pos.mpr hc) (B := A n (i,false))
  have hXnorm (n : ℕ) (i : I) : rectHSNorm (d n) (X n i) ≤ c⁻¹ :=
    scaled_positive_contraction_hs (hd n) (hA n (i,true)) (hA1 n (i,true)) c⁻¹ (inv_nonneg.mpr hc.le)
  have hEnorm (n : ℕ) (i : I) : rectHSNorm (d n) (E n i) ≤ 1 :=
    positive_contraction_normalized_hs_le_one (hd n) (hE n i).nonneg (hE n i).le_one
  refine ⟨E,hE,fun i j => ?_⟩
  have hdiff : Tendsto (fun n => matrixMoments (X n) i j-matrixMoments (E n) i j) atTop (nhds 0) := by
    apply squeeze_zero_norm (fun n => ?_)
      (show Tendsto (fun n => rectHSNorm (d n) (E n i-X n i)*c⁻¹+
        rectHSNorm (d n) (E n j-X n j)) atTop (nhds 0) from by
        simpa using ((herr i).mul_const c⁻¹).add (herr j))
    have h := normalized_real_trace_pair_error (d n) (X n i) (X n j) (E n i) (E n j)
    rw [(hX n i).isSelfAdjoint.star_eq,(hE n i).isSelfAdjoint.star_eq,
      rectHSNorm_sub_comm (d n) (X n i) (E n i),
      rectHSNorm_sub_comm (d n) (X n j) (E n j)] at h
    change |matrixMoments (X n) i j-matrixMoments (E n) i j| ≤ _ at h
    rw [Real.norm_eq_abs]
    exact h.trans (by
      have h1 := mul_le_mul_of_nonneg_left (hXnorm n j) (rectHSNorm_nonneg (d n) (E n i-X n i))
      have h2 := mul_le_mul_of_nonneg_right (hEnorm n i) (rectHSNorm_nonneg (d n) (E n j-X n j))
      linarith)
  have hxm : Tendsto (fun n => matrixMoments (X n) i j) atTop
      (nhds (c⁻¹^2*m (i,true) (j,true))) := by
    convert (hm (i,true) (j,true)).const_mul (c⁻¹^2) using 1
    funext n
    exact scaled_matrix_moments (fun k : I => A n (k,true)) c⁻¹ i j
  simpa only [sub_sub_cancel,sub_zero] using hxm.sub hdiff

theorem paired_povm_projection_recovery (m : Moments (I × Bool)) (hm : MatrixPOVMApproximable m)
    (c : ℝ) (hc : 0<c) (horth : ∀ i, m (i,true) (i,false)=0)
    (hvar : ∀ i, m (i,true) (i,true)+2*m (i,true) (i,false)+m (i,false) (i,false)-
      2*c*((∑ v, m (i,true) v)+(∑ v, m (i,false) v))+c^2=0) :
    MatrixApproximable (fun i j => c⁻¹^2*m (i,true) (j,true)) := by
  obtain ⟨x,hx,hlim⟩ := mem_closure_iff_seq_limit.mp hm
  choose d hd A hA hs he using hx
  have hconv (u v : I × Bool) : Tendsto (fun n => matrixMoments (A n) u v) atTop (nhds (m u v)) := by
    have h := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim u)) v
    simpa only [he] using h
  obtain ⟨E,hE,hconvE⟩ := paired_povm_recovery_sequence d hd A hA hs m hconv c hc horth hvar
  apply matrixApproximable_isClosed.mem_of_tendsto
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hconvE i j)
  exact Eventually.of_forall fun n => (matrixApproximable_iff_mem_closure _).mpr
    (subset_closure ⟨d n,hd n,E n,fun i => ⟨(hE n i).isIdempotentElem.eq,(hE n i).isSelfAdjoint⟩,rfl⟩)

end SynchronousBinary
