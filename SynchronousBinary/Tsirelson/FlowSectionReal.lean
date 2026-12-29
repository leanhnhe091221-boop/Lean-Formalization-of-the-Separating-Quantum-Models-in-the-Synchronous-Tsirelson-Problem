import SynchronousBinary.Tsirelson.FlowSectionGenerators
import SynchronousBinary.Tsirelson.PhysicalRotate

/-! Complexification of a prescribed real family of generator maps.
Their actual values on real matrix units survive the passage to the
trace-adjoint frame, as required by the coefficient formulas in §9.2. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000
namespace SynchronousBinary.Tsirelson.Physical
open Matrix Response
variable {n : ℕ}

def extendReal (T : Rigid.Mat n →ₗ[ℝ] Rigid.Mat n) :
    Mat (Rigid.Site n) →ₗ[ℂ] Mat (Rigid.Site n) where
  toFun X := ∑ i, ∑ j, X i j • cplx (T (Matrix.single i j 1))
  map_add' X Y := by simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' z X := by
    simp only [Matrix.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

@[simp] theorem extendReal_cplx (T : Rigid.Mat n →ₗ[ℝ] Rigid.Mat n) (X : Rigid.Mat n) :
    extendReal T (cplx X) = cplx (T X) := by
  change (∑ i, ∑ j, (X i j:ℂ) • cplx (T (Matrix.single i j 1))) = _
  conv_rhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : Matrix.single i j (X i j) = X i j • Matrix.single i j (1:ℝ) := by
    ext k l
    simp [Matrix.single_apply]
  rw [he,map_smul,map_smul,Complex.coe_smul]

theorem mat_decompose (X : Mat (Rigid.Site n)) :
    ∃ R S : Rigid.Mat n, X = cplx R + Complex.I • cplx S := by
  refine ⟨X.map Complex.re, X.map Complex.im, ?_⟩
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,cplx_apply,Matrix.map_apply,smul_eq_mul]
  rw [mul_comm,Complex.re_add_im]

theorem extendReal_star (T : Rigid.Mat n →ₗ[ℝ] Rigid.Mat n)
    (ht : ∀ X, T Xᵀ = -(T X)ᵀ) (X : Mat (Rigid.Site n)) :
    extendReal T (star X) = -star (extendReal T X) := by
  obtain ⟨R,S,rfl⟩ := mat_decompose X
  simp only [star_add,star_smul,star_cplx,map_add,map_smul,extendReal_cplx,ht,
    map_neg,smul_neg,neg_add]

theorem cplx_E (X : Rigid.Mat n) :
    E (cplx X) = cplx ((X.trace / (Fintype.card (Rigid.Site n):ℝ)) • (1:Rigid.Mat n)) := by
  rw [E_apply,cplx_trace,map_smul,map_one,← Complex.coe_smul,Complex.ofReal_div,Complex.ofReal_natCast]

theorem extendReal_lift (w : Rigid.Weights n)
    (T : Fin 4 → Rigid.Mat n →ₗ[ℝ] Rigid.Mat n)
    (hl : ∀ X, ∑ i, realW w i • bracket (T i X) (realS w i) =
      X - (X.trace / (Fintype.card (Rigid.Site n):ℝ)) • (1:Rigid.Mat n))
    (X : Mat (Rigid.Site n)) :
    ∑ i, (ofWeights w).w i • D ((ofWeights w).s i) (extendReal (T i) X) = X - E X := by
  have e (R : Rigid.Mat n) :
      ∑ i, (ofWeights w).w i • D ((ofWeights w).s i) (extendReal (T i) (cplx R)) =
        cplx R - E (cplx R) := by
    rw [cplx_E,←map_sub,← hl,map_sum]
    simp only [map_smul,bracket,map_sub,map_mul,extendReal_cplx,D_apply]
    rfl
  obtain ⟨R,S,rfl⟩ := mat_decompose X
  simp only [map_add,map_smul,smul_add,Finset.sum_add_distrib]
  rw [e]
  simp_rw [smul_comm (_ : ℝ) Complex.I,← Finset.smul_sum]
  rw [e,smul_sub]
  abel

def realGenerators (w : Rigid.Weights n)
    (T : Fin 4 → Rigid.Mat n →ₗ[ℝ] Rigid.Mat n)
    (ht : ∀ i X, T i Xᵀ = -(T i X)ᵀ)
    (hl : ∀ X, ∑ i, realW w i • bracket (T i X) (realS w i) =
      X - (X.trace / (Fintype.card (Rigid.Site n):ℝ)) • (1:Rigid.Mat n))
    (h1 : ∀ i, T i 1 = 0) : Generators (ofWeights w) where
  T i := extendReal (T i)
  one i := by rw [← map_one (cplx (n := n)),extendReal_cplx,h1,map_zero]
  star_T i := extendReal_star _ (ht i)
  lift := extendReal_lift w T hl

end SynchronousBinary.Tsirelson.Physical
