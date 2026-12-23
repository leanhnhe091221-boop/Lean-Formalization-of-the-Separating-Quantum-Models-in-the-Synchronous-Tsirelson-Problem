import SynchronousBinary.Eight.Clocks.ClockCoordinateDefinitions
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Tactic.Module

/-! The explicit clock columns are isometries and their range operators are projections. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace SynchronousBinary.ClockCoordinates
open WithLp
open scoped InnerProduct
variable {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

@[simp] lemma column_left (a b : I → ℝ) (π : I ≃ I) (u : Fiber I H) (j : I) :
    column a b π u (Sum.inl j)=(a (π.symm j):ℂ) • u (π.symm j) := rfl
@[simp] lemma column_right (a b : I → ℝ) (π : I ≃ I) (u : Fiber I H) (i : I) :
    column a b π u (Sum.inr i)=(b i:ℂ) • u i := rfl
@[simp] lemma row_apply (a b : I → ℝ) (π : I ≃ I) (u : Space I H) (i : I) :
    row a b π u i=(a i:ℂ) • u (Sum.inl (π i))+(b i:ℂ) • u (Sum.inr i) := rfl

lemma row_column (a b : I → ℝ) (π : I ≃ I) (hab : ∀ i, a i^2+b i^2=1) :
    (row a b π).comp (column a b π)=(1 : Fiber I H →L[ℂ] Fiber I H) := by
  ext u i
  simp only [ContinuousLinearMap.comp_apply,row_apply,column_left,column_right,Equiv.symm_apply_apply,
    smul_smul,← add_smul]
  have hi : (a i:ℂ)*(a i:ℂ)+(b i:ℂ)*(b i:ℂ)=1 := by exact_mod_cast (by simpa only [pow_two] using hab i)
  rw [hi,one_smul]
  rfl

lemma column_inner (a b : I → ℝ) (π : I ≃ I) (u : Fiber I H) (v : Space I H) :
    inner ℂ (column a b π u) v=inner ℂ u (row a b π v) := by
  simp only [PiLp.inner_apply,Fintype.sum_sum_type,column_left,column_right,row_apply,
    inner_smul_left,inner_add_right,inner_smul_right,Complex.conj_ofReal,Finset.sum_add_distrib]
  rw [show (∑ j, (a (π.symm j):ℂ)*inner ℂ (u (π.symm j)) (v (Sum.inl j)))=
      ∑ i, (a i:ℂ)*inner ℂ (u i) (v (Sum.inl (π i))) from by
    simpa only [Equiv.symm_apply_apply] using (π.sum_comp
      (fun j => (a (π.symm j):ℂ)*inner ℂ (u (π.symm j)) (v (Sum.inl j)))).symm]

variable [CompleteSpace H]

lemma row_eq_adjoint (a b : I → ℝ) (π : I ≃ I) : (row a b π : Space I H →L[ℂ] Fiber I H)=(column a b π).adjoint := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (column_inner a b π u v).symm

lemma projection_isStarProjection (a b : I → ℝ) (π : I ≃ I)
    (hab : ∀ i, a i^2+b i^2=1) : IsStarProjection (projection a b π : Space I H →L[ℂ] Space I H) := by
  constructor
  · change ((column a b π).comp (row a b π)).comp ((column a b π).comp (row a b π)) =
      (projection a b π : Space I H →L[ℂ] Space I H)
    rw [ContinuousLinearMap.comp_assoc,← ContinuousLinearMap.comp_assoc (row a b π),
      row_column a b π hab]
    rfl
  · rw [projection,row_eq_adjoint]
    exact ContinuousLinearMap.isSelfAdjoint_iff'.mpr (by simp)

lemma column_norm_sq (a b : I → ℝ) (π : I ≃ I) (hab : ∀ i, a i^2+b i^2=1)
    (u : Fiber I H) : ‖column a b π u‖^2=‖u‖^2 := by
  have h := (column a b π).apply_norm_sq_eq_inner_adjoint_right u
  rw [← row_eq_adjoint,row_column a b π hab] at h
  simpa only [one_apply_eq_self,inner_self_eq_norm_sq] using h

lemma projection_norm_sq (a b : I → ℝ) (π : I ≃ I) (hab : ∀ i, a i^2+b i^2=1)
    (u : Space I H) : ‖projection a b π u‖^2=∑ i, ‖row a b π u i‖^2 := by
  change ‖column a b π (row a b π u)‖^2=_
  rw [column_norm_sq a b π hab,PiLp.norm_sq_eq_of_L2]

end SynchronousBinary.ClockCoordinates
