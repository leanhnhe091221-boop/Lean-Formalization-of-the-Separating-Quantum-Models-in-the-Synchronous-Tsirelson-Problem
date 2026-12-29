import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Trace

/-! Determinant variation at the identity in arbitrary finite dimension,
including dimension zero. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Balance
open Matrix

theorem det_at_one {ι : Type*} [DecidableEq ι] [Fintype ι]
    (M : ℝ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) (h0 : M 0 = 1)
    (hd : ∀ i j, HasDerivAt (fun t => M t i j) (A i j) 0) :
    HasDerivAt (fun t => (M t).det) A.trace 0 := by
  have hσ (σ : Equiv.Perm ι) :=
    (HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i t => M t (σ i) i) (f' := fun i => A (σ i) i)
      fun i _ => hd _ _).const_mul (((Equiv.Perm.sign σ : ℤ) : ℂ))
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hσ σ)
  simp only [h0, ← Matrix.det_apply'] at h
  convert! h using 1
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp [Matrix.trace,Matrix.diag, Matrix.one_apply,Equiv.Perm.one_apply]
  · intro σ _ hs
    have hn (i : ι) : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_contra! he
      apply hs
      ext j
      change σ j = j
      by_cases hj : j = i
      · subst j
        by_contra hi
        exact hi (σ.injective (he (σ i) hi))
      exact he j hj
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨j,hj,hj'⟩ := hn i
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
        (by rw [Matrix.one_apply,if_neg hj']),zero_smul]
  · simp

theorem quadratic_det_deriv {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (A B : E →ₗ[ℂ] E) :
    HasDerivAt (fun t : ℝ => LinearMap.det
      (1 + (t:ℂ) • A + (t:ℂ)^2 • B)) (LinearMap.trace ℂ E A) 0 := by
  let b := Module.finBasis ℂ E
  simp only [← LinearMap.det_toMatrix b, LinearMap.trace_eq_matrix_trace ℂ b]
  apply det_at_one
  · simp
  intro i j
  have ht : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ)))
  have h := ((hasDerivAt_const (0:ℝ) ((1 : Matrix _ _ ℂ) i j)).add
    (ht.mul_const ((LinearMap.toMatrix b b A) i j))).add
      ((ht.pow 2).mul_const ((LinearMap.toMatrix b b B) i j))
  simp only [map_add,map_smul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  simpa using! h

end SynchronousBinary.Tsirelson.Weighted.Balance
