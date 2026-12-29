import SynchronousBinary.Tsirelson.CornerPhaseOrder
import SynchronousBinary.Tsirelson.RigidTraceMatrix

/-! The dimension-free trace Lipschitz inequality in §12.2. First apply
ordered eigenvalue comparison to comparable matrices. Pass to a common
upper bound by adding the positive part of their difference. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open MatrixAnalysis
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

variable {d : ℕ}

private theorem ordered_lipschitz {A B : CMatrix d} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (h : A ≤ B) (f : ℝ → ℝ) (L : ℝ)
    (hlip : ∀ x y, |f x - f y| ≤ L * |x-y|) :
    |(normalizedTrace (cfc f A)).re - (normalizedTrace (cfc f B)).re| ≤
      L * ((normalizedTrace B).re - (normalizedTrace A).re) := by
  rw [matrix_cfc_trace hA.isHermitian,matrix_cfc_trace hB.isHermitian,
    normalizedTrace_eq_eigenvalue_sum hB.isHermitian,normalizedTrace_eq_eigenvalue_sum hA.isHermitian,
    ← sub_div,← sub_div,abs_div,Nat.abs_cast,← mul_div_assoc,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hi := matrix_eigenvalues_le hA.isHermitian hB.isHermitian h i
  exact (hlip _ _).trans_eq (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hi)])

theorem abs_trace_eq (A : CMatrix d) (hA : IsSelfAdjoint A) :
    (normalizedTrace (cfc (fun x : ℝ => |x|) A)).re =
      2*(normalizedTrace A⁺).re - (normalizedTrace A).re := by
  rw [matrix_posPart_eq_cfc,matrix_cfc_trace hA.isHermitian,
    matrix_cfc_trace hA.isHermitian,normalizedTrace_eq_eigenvalue_sum hA.isHermitian,
    ← mul_div_assoc,← sub_div,Finset.mul_sum,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rcases le_total 0 (hA.isHermitian.eigenvalues i) with h|h
  · rw [abs_of_nonneg h,max_eq_left h]; ring
  · rw [abs_of_nonpos h,max_eq_right h]; ring

theorem matrix_trace_lipschitz (A B : CMatrix d) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (f : ℝ → ℝ) (L : ℝ) (_hL : 0 ≤ L) (hlip : ∀ x y, |f x - f y| ≤ L * |x-y|) :
    |(normalizedTrace (cfc f A)).re - (normalizedTrace (cfc f B)).re| ≤
      L * (normalizedTrace (cfc (fun x : ℝ => |x|) (A-B))).re := by
  let C := B + (A-B)⁺
  have hC : IsSelfAdjoint C := hB.add (CFC.posPart_nonneg _).isSelfAdjoint
  have hBC : B ≤ C := le_add_of_nonneg_right (CFC.posPart_nonneg _)
  have hAC : A ≤ C := by
    rw [show C = (A-B)⁺ + B by exact add_comm _ _]
    apply sub_le_iff_le_add.mp
    exact (CFC.posPart_sub_negPart (A-B) (hA.sub hB)).symm.le.trans
      (sub_le_self _ (CFC.negPart_nonneg _))
  have ha := ordered_lipschitz hA hC hAC f L hlip
  have hb := ordered_lipschitz hB hC hBC f L hlip
  rw [abs_sub_comm] at hb
  apply (abs_sub_le _ (normalizedTrace (cfc f C)).re _).trans
  apply (add_le_add ha hb).trans_eq
  rw [abs_trace_eq _ (hA.sub hB),normalizedTrace_sub,Complex.sub_re]
  dsimp only [C]
  rw [normalizedTrace_add,Complex.add_re]
  ring

theorem trace_norm_sign (A : CMatrix d) (hA : IsSelfAdjoint A) :
    ∃ R : CMatrix d, ‖R‖ ≤ 1 ∧
      (normalizedTrace (cfc (fun x : ℝ => |x|) A)).re = (normalizedTrace (A*R)).re := by
  obtain ⟨P,hP,he,_⟩ := normalizedTrace_posPart_variational hA.isHermitian
  let R := P-(1-P)
  have hsq : R * R = 1 := by
    dsimp only [R]
    simp only [sub_mul,mul_sub,mul_one,one_mul,hP.isIdempotentElem.eq]
    abel
  have hs : star R = R := by simp only [R,star_sub,star_one,hP.isSelfAdjoint.star_eq]
  refine ⟨R,?_,?_⟩
  · have hu : R ∈ unitary (CMatrix d) := by
      exact ⟨by rw [hs,hsq],by rw [hs,hsq]⟩
    simpa only [one_mul] using (CStarRing.norm_mul_mem_unitary (1 : CMatrix d) hu).le.trans
      (IsStarProjection.one _).norm_le
  · rw [abs_trace_eq _ hA,← he]
    simp only [R,mul_sub,mul_one,normalizedTrace_sub,Complex.sub_re]
    ring

end SynchronousBinary.Tsirelson.Response
