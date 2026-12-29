import SynchronousBinary.BinaryProjectionPOVM
import SynchronousBinary.VonNeumannCStarOrder
import SynchronousBinary.POVMMomentReindex
import SynchronousBinary.Tsirelson.Definitions

/-! Section 6. Moment geometry of the corner POVMs and the last step from
POVM moments to arbitrary projection families. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open MatrixAnalysis Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Recovery
variable {I K : Type*} [Fintype I] [Fintype K]

/-- A matrix-limit POVM has total moment mass one. -/
theorem mass {M : Moments I} (h : MatrixPOVMApproximable M) :
    ∑ u, ∑ v, M u v = 1 := by
  have hc : IsClosed {x : Moments I | ∑ u, ∑ v, x u v = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  refine (closure_minimal (s := {x : Moments I | MatrixPOVMRealizable x}) ?_ hc) h
  rintro _ ⟨d,hd,A,_,hs,rfl⟩
  change ∑ u, ∑ v, matrixMoments A u v = 1
  have hn : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [matrix_povm_row_sum A hs, ← Finset.sum_div, ← Complex.re_sum,
    ← Matrix.trace_sum, hs, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re, div_self hn]

/-- Trace Cauchy–Schwarz against a positive contraction, continued to the closure. -/
theorem row_bound {M : Moments I} (h : MatrixPOVMApproximable M) (u v w : I) :
    (M u w - M v w) ^ 2 ≤ M u u - M u v - M v u + M v v := by
  have hc : IsClosed {x : Moments I |
      (x u w - x v w) ^ 2 ≤ x u u - x u v - x v u + x v v} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine (closure_minimal (s := {x : Moments I | MatrixPOVMRealizable x}) ?_ hc) h
  rintro _ ⟨d,hd,A,hA,hs,rfl⟩
  have h₁ := (normalized_real_trace_star_mul_le d (A u - A v) (A w)).trans
    ((mul_le_mul_of_nonneg_left
      (positive_contraction_normalized_hs_le_one hd (hA w)
        (matrix_povm_component_le_one A hA hs w))
      (rectHSNorm_nonneg d (A u - A v))).trans_eq (mul_one _))
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs,rectHSNorm_sq_trace_div] at h₂
  simp only [star_sub,(hA u).isSelfAdjoint.star_eq,(hA v).isSelfAdjoint.star_eq,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re,sub_div] at h₂
  simp only [Set.mem_ofPred_eq,matrixMoments]
  linarith only [h₂]

/-- Coarse graining the repeated outcomes preserves actual matrix approximability. -/
theorem collect {M : Moments (I × K)} (h : MatrixPOVMApproximable M) :
    MatrixPOVMApproximable (fun i j => ∑ k, ∑ l, M (i,k) (j,l)) := by
  let f := fun x : Moments (I × K) => fun i j => ∑ k, ∑ l, x (i,k) (j,l)
  have hf : Continuous f := by unfold f; fun_prop
  have hp := mem_closure_image hf.continuousAt h
  apply closure_mono _ hp
  rintro _ ⟨_, ⟨d,hd,A,hA,hs,rfl⟩,rfl⟩
  refine ⟨d,hd,(fun i => ∑ k, A (i,k)),
    fun i => Finset.sum_nonneg (fun _ _ => hA _), (Fintype.sum_prod_type A).symm.trans hs,?_⟩
  funext i j
  simp only [f,matrixMoments,Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,
    Complex.re_sum,Finset.sum_div]
  exact Finset.sum_comm

/-- The replicated target of (6.1). Each of the m outcomes is repeated m times. -/
def copies {m : ℕ} (M : Moments (Fin m)) : Moments (Fin m × Fin m) :=
  fun u v => M u.1 v.1 / (m : ℝ) ^ 2

theorem collect_copies {m : ℕ} [NeZero m] (M : Moments (Fin m)) (i j : Fin m) :
    (∑ k, ∑ l, copies M (i,k) (j,l)) = M i j := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp only [copies,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem copies_mass {m : ℕ} [NeZero m] (M : Moments (Fin m)) :
    (∑ u, ∑ v, copies M u v) = ∑ i, ∑ j, M i j := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => collect_copies M i j

/-- Proposition 6.1 expressed in the matrix POVM closure. -/
def POVMTransfer : Prop :=
  ∀ {m : ℕ} [NeZero m] {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ), τ 1 = 1 → (∀ a b, τ (a*b) = τ (b*a)) →
    ∀ T : Fin m → A, (∀ i, 0 ≤ T i) → ∑ i, T i = 1 →
      MatrixPOVMApproximable (fun i j => (τ (T i*T j)).re)

theorem povmTransfer_any_index (H : POVMTransfer) {J : Type} [Fintype J] [Nonempty J]
    {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hn : τ 1 = 1) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (T : J → A) (hp : ∀ i, 0 ≤ T i) (hs : ∑ i, T i = 1) :
    MatrixPOVMApproximable (fun i j => (τ (T i*T j)).re) := by
  let e := Fintype.equivFin J
  let : NeZero (Fintype.card J) := ⟨Fintype.card_ne_zero⟩
  have h := H τ hn ht (fun i => T (e.symm i)) (fun i => hp _) ((e.symm.sum_comp T).trans hs)
  simpa only [Equiv.symm_apply_apply] using matrixPOVMApproximable_reindex e _ h

end Recovery

/-- Corollary 6.2, conditional only on the POVM conclusion of Proposition 6.1.
The paired effects are scaled by the reciprocal of the question count. -/
theorem all_E_of_povm_transfer (H : Recovery.POVMTransfer) (h : ℕ) (hh : 0 < h) : E h := by
  let : NeZero h := ⟨hh.ne'⟩
  rintro M ⟨r⟩
  have hm : (fun i j => (r.trace (r.projections i * r.projections j)).re) = M :=
    funext fun i => funext fun j => (r.moments i j).symm
  rw [← hm]
  apply binaryProjectionEffects_approximable_implies r.trace r.normalized r.projections r.isProjection
  exact Recovery.povmTransfer_any_index H r.trace r.normalized r.cyclic _
    (binaryProjectionEffects_nonneg _ r.isProjection _ (inv_nonneg.mpr (Nat.cast_nonneg _)))
    (binaryProjectionEffects_sum r.projections)

end SynchronousBinary.Tsirelson
