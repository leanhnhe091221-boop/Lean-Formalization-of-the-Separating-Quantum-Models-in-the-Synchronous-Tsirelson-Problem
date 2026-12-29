import SynchronousBinary.Tsirelson.ArithmeticMinpoly
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Extracting a polynomial minor from coordinates in the parameter
field. A single nonzero scalar clears all matrix entries. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Finset
set_option maxHeartbeats 850000

/-- Every element of the parameter field has a polynomial fraction
presentation regular at the given point. -/
theorem parameter_fraction (ξ : GapVector) (x : ℝ) (hx : x ∈ parameterField ξ) :
    ∃ P Q : GapPolynomial, evReal ξ Q ≠ 0 ∧ evReal ξ P = x * evReal ξ Q := by
  refine IntermediateField.adjoin_induction ℚ
    (p := fun x _ => ∃ P Q : GapPolynomial, evReal ξ Q ≠ 0 ∧ evReal ξ P = x * evReal ξ Q)
    ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩
    exact ⟨MvPolynomial.X i,1,by simp,by simp [evReal]⟩
  · intro q
    exact ⟨MvPolynomial.C q,1,by simp,by simp [evReal]⟩
  · rintro x y _ _ ⟨A,B,hB,hA⟩ ⟨P,Q,hQ,hP⟩
    refine ⟨A*Q+B*P,B*Q,by rw [map_mul]; exact mul_ne_zero hB hQ,?_⟩
    rw [map_add,map_mul,map_mul,map_mul,hA,hP]
    ring
  · rintro x _ ⟨A,B,hB,hA⟩
    by_cases h : x = 0
    · exact ⟨0,1,by simp,by simp [h]⟩
    exact ⟨B,A,by rw [hA]; exact mul_ne_zero h hB,by rw [hA,inv_mul_cancel_left₀ h]⟩
  · rintro x y _ _ ⟨A,B,hB,hA⟩ ⟨P,Q,hQ,hP⟩
    refine ⟨A*P,B*Q,by rw [map_mul]; exact mul_ne_zero hB hQ,?_⟩
    rw [map_mul,map_mul,hA,hP]
    ring

theorem parameter_common_denominator {I : Type*} [Fintype I] (ξ : GapVector)
    (u : I → parameterField ξ) :
    ∃ (P : I → GapPolynomial) (L : GapPolynomial), evReal ξ L ≠ 0 ∧
      ∀ i, evReal ξ (P i) = evReal ξ L * (u i : ℝ) := by
  classical
  choose A B hB hA using fun i => parameter_fraction ξ (u i) (u i).property
  refine ⟨fun i => A i * ∏ k ∈ univ.erase i, B k,∏ k, B k,?_,?_⟩
  · rw [map_prod]
    exact prod_ne_zero_iff.mpr (fun i _ => hB i)
  · intro i
    rw [← mul_prod_erase univ B (mem_univ i), map_mul, map_mul,hA]
    ring


/-- A full-row-rank matrix admits a nonsingular square column submatrix. -/
theorem exists_nonsingular_minor {J K : Type*} [Fintype J] [DecidableEq J]
    [Field K] {D : ℕ} (M : Matrix J (Fin D) K) (h : LinearIndependent K M.row) :
    ∃ η : J → Fin D, (M.submatrix id η).det ≠ 0 := by
  classical
  obtain ⟨f,hf,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range M.col)
  have he := h.rank_matrix
  rw [Matrix.rank_eq_finrank_span_cols] at he
  let e := Fintype.equivFinOfCardEq he.symm
  choose η hη using fun j : J => hf (e j)
  have hcol : (M.submatrix id η).col = f ∘ e := by
    funext j
    exact hη j
  refine ⟨η,?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_cols_iff_isUnit,hcol]
  exact hi.comp e e.injective


/-- Independent values in the span of the first D powers have a nonzero
polynomial coordinate minor after clearing a common denominator. -/
theorem coordinate_minor {J : Type*} [Fintype J] [DecidableEq J]
    (ξ : GapVector) (v : J → ℝ) (α : ℝ) (D : ℕ)
    (h : LinearIndependent (parameterField ξ) v)
    (hv : ∀ j, ∃ p : Polynomial (parameterField ξ),
      p.natDegree < D ∧ Polynomial.aeval α p = v j) :
    ∃ (A : Matrix J (Fin D) GapPolynomial) (η : J → Fin D) (L : GapPolynomial),
      (A.submatrix id η).det ≠ 0 ∧ evReal ξ L ≠ 0 ∧
      ∀ j, evReal ξ L * v j = ∑ i : Fin D, evReal ξ (A j i) * α ^ (i : ℕ) := by
  choose p hp he using hv
  obtain ⟨P,L,hL,hP⟩ := parameter_common_denominator ξ
    (fun ji : J × Fin D => (p ji.1).coeff ji.2.val)
  let A : Matrix J (Fin D) GapPolynomial := Matrix.of fun j i => P (j,i)
  have ha (j : J) : evReal ξ L * v j = ∑ i : Fin D, evReal ξ (A j i) * α ^ (i : ℕ) := by
    rw [← he j, Polynomial.aeval_eq_sum_range' (hp j), ← Fin.sum_univ_eq_sum_range,
      mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold A
    rw [Algebra.smul_def,IntermediateField.algebraMap_apply,← mul_assoc,Matrix.of_apply,hP]
  let M := A.map (evK ξ)
  let F : (Fin D → parameterField ξ) →ₗ[parameterField ξ] ℝ :=
    { toFun := fun c => (evReal ξ L)⁻¹ * ∑ i : Fin D, (c i : ℝ) * α ^ (i : ℕ)
      map_add' := by
        intro a b
        simp [add_mul,sum_add_distrib,mul_add]
      map_smul' := by
        intro t c
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Algebra.smul_def,
          IntermediateField.algebraMap_apply,IntermediateField.coe_mul,mul_assoc,← mul_sum]
        ring }
  have hM : LinearIndependent (parameterField ξ) M.row := by
    apply LinearIndependent.of_comp F
    have hf : F ∘ M.row = v := by
      funext j
      change (evReal ξ L)⁻¹ * (∑ i : Fin D,
        algebraMap (parameterField ξ) ℝ (evK ξ (A j i)) * α ^ (i : ℕ)) = v j
      simp only [← RingHom.comp_apply,evK_compat]
      rw [← ha j,inv_mul_cancel_left₀ hL]
    rwa [hf]
  obtain ⟨η,hη⟩ := exists_nonsingular_minor M hM
  refine ⟨A,η,L,?_,hL,ha⟩
  intro hz
  apply hη
  change ((evK ξ).mapMatrix (A.submatrix id η)).det = 0
  rw [← RingHom.map_det,hz,map_zero]

end SynchronousBinary.Tsirelson.Word
