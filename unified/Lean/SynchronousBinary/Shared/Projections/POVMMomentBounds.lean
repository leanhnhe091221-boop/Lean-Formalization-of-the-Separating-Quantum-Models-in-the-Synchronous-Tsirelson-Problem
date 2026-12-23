import SynchronousBinary.Shared.Projections.POVMMomentDefinitions
import SynchronousBinary.Matrix.Spectral.MatrixPositiveContractionBounds

/-! Positivity, normalization and uniform bounds for matrix POVM moments. -/
noncomputable section
namespace SynchronousBinary
open Matrix MatrixAnalysis
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] {d : ℕ}

lemma matrix_positive_trace_product {A B : CMatrix d} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ (A*B).trace := by
  have hp := ((CFC.sqrt_nonneg B).isSelfAdjoint.conjugate_nonneg hA).posSemidef.trace_nonneg
  rw [Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self B hB] at hp
  simpa only [Matrix.trace_mul_comm B A] using hp

lemma matrix_povm_component_le_one (A : I → CMatrix d)
    (hA : ∀ i, 0 ≤ A i) (hs : ∑ i, A i=1) (i : I) : A i ≤ 1 := by
  rw [← hs]
  exact Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ i)

lemma matrix_povm_row_sum (A : I → CMatrix d) (hs : ∑ i, A i=1) (i : I) :
    (∑ j, matrixMoments A i j)=(A i).trace.re/d := by
  simp only [matrixMoments,← Finset.sum_div,← Complex.re_sum,← Matrix.trace_sum,
    ← Matrix.mul_sum,hs,Matrix.mul_one]

lemma matrix_povm_moments_bounds (hd : 0<d) (A : I → CMatrix d)
    (hA : ∀ i, 0 ≤ A i) (hs : ∑ i, A i=1) (i j : I) :
    0 ≤ matrixMoments A i j ∧ matrixMoments A i j ≤ 1 := by
  have hp := (Complex.nonneg_iff.mp (matrix_positive_trace_product (hA i) (hA j))).1
  have hq := (Complex.nonneg_iff.mp
    (matrix_positive_trace_product (hA i) (sub_nonneg.mpr (matrix_povm_component_le_one A hA hs j)))).1
  have hi := real_trace_mono (matrix_povm_component_le_one A hA hs i)
  have hd' : (0:ℝ)<d := Nat.cast_pos.mpr hd
  constructor
  · exact div_nonneg hp hd'.le
  · change (A i*A j).trace.re/(d:ℝ) ≤ 1
    rw [div_le_one hd']
    simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,Complex.sub_re] at hq
    simp only [Matrix.trace_one,Fintype.card_fin,Complex.natCast_re] at hi
    linarith

lemma matrixPOVMRealizable_symmetric {m : Moments I} (hm : MatrixPOVMRealizable m) :
    ∀ i j, m i j=m j i := by
  obtain ⟨d,hd,A,hA,hs,rfl⟩ := hm
  intro i j
  simp only [matrixMoments,Matrix.trace_mul_comm (A i) (A j)]

lemma matrixPOVMRealizable_bounds {m : Moments I} (hm : MatrixPOVMRealizable m) :
    m ∈ Set.Icc (0 : Moments I) 1 := by
  obtain ⟨d,hd,A,hA,hs,rfl⟩ := hm
  exact ⟨fun i j => (matrix_povm_moments_bounds hd A hA hs i j).1,
    fun i j => (matrix_povm_moments_bounds hd A hA hs i j).2⟩

lemma matrixPOVMApproximable_isCompact : IsCompact {m : Moments I | MatrixPOVMApproximable m} := by
  apply (isCompact_Icc : IsCompact (Set.Icc (0 : Moments I) 1)).of_isClosed_subset isClosed_closure
  exact closure_minimal (fun _ hm => matrixPOVMRealizable_bounds hm) isClosed_Icc

lemma matrixPOVMApproximable_symmetric {m : Moments I} (hm : MatrixPOVMApproximable m) :
    ∀ i j, m i j=m j i := by
  intro i j
  have hc : IsClosed {x : Moments I | x i j=x j i} := isClosed_eq (by fun_prop) (by fun_prop)
  exact (closure_minimal (fun _ hx => matrixPOVMRealizable_symmetric hx i j) hc) hm

lemma matrixPOVMApproximable_iff {m : Moments I} :
    MatrixPOVMApproximable m ↔ ∀ ε : ℝ, 0<ε →
      ∃ x : Moments I, MatrixPOVMRealizable x ∧ ∀ i j, |m i j-x i j|<ε := by
  rw [MatrixPOVMApproximable,Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨x,hx,he⟩ := h ε hε
    exact ⟨x,hx,fun i j => by
      simpa only [Real.dist_eq] using (dist_pi_lt_iff hε).mp ((dist_pi_lt_iff hε).mp he i) j⟩
  · intro h ε hε
    obtain ⟨x,hx,he⟩ := h ε hε
    exact ⟨x,hx,(dist_pi_lt_iff hε).mpr fun i => (dist_pi_lt_iff hε).mpr fun j => by
      simpa only [Real.dist_eq] using he i j⟩

end SynchronousBinary
