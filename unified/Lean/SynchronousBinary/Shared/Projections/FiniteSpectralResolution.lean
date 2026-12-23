import SynchronousBinary.Shared.Projections.SpectralSylvesterDefinitions
import Mathlib.Tactic

/-! Spectral identities for an actual finite orthogonal projection resolution.
The positive and negative projections are the explicit sign-filtered sums. -/
noncomputable section
namespace SynchronousBinary.FiniteSpectral
open scoped BigOperators
variable {A I : Type*} [CStarAlgebra A] [Fintype I] [DecidableEq I]

lemma projection_sum (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (s : Finset I) (i : I) :
    e i*(∑ j∈s, e j)=if i∈s then e i else 0 := by
  classical
  rw [Finset.mul_sum]
  by_cases hi : i∈s
  · rw [if_pos hi,Finset.sum_eq_single i]
    · exact (he i).isIdempotentElem.eq
    · intro j _ hji
      exact horth i j hji.symm
    · exact fun h => (h hi).elim
  · rw [if_neg hi]
    exact Finset.sum_eq_zero (fun j hj => horth i j (fun h => hi (h ▸ hj)))

lemma sum_projection (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (s : Finset I) :
    IsStarProjection (∑ i∈s, e i) := by
  classical
  constructor
  · show (∑ i∈s, e i)*(∑ i∈s, e i)=∑ i∈s, e i
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i hi => (projection_sum e he horth s i).trans (if_pos hi))
  · show star (∑ i∈s, e i)=∑ i∈s, e i
    rw [star_sum]
    exact Finset.sum_congr rfl (fun i _ => (he i).isSelfAdjoint.star_eq)

lemma operator_selfAdjoint (e : I → A) (he : ∀ i, IsStarProjection (e i)) (ν : I → ℝ) :
    IsSelfAdjoint (operator e ν) := by
  change star (∑ i, ν i • e i)=∑ i, ν i • e i
  simp only [star_sum,star_smul,star_trivial,(he _).isSelfAdjoint.star_eq]

lemma projection_operator (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (ν : I → ℝ) (i : I) :
    e i*operator e ν=ν i • e i := by
  classical
  rw [operator,Finset.mul_sum,Finset.sum_eq_single i]
  · rw [mul_smul_comm,(he i).isIdempotentElem.eq]
  · intro j _ hji
    rw [mul_smul_comm,horth i j hji.symm,smul_zero]
  · simp

lemma operator_projection (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (ν : I → ℝ) (i : I) :
    operator e ν*e i=ν i • e i := by
  have h := congrArg star (projection_operator e he horth ν i)
  simpa only [star_mul,(he i).isSelfAdjoint.star_eq,(operator_selfAdjoint e he ν).star_eq,
    star_smul,star_trivial] using h

theorem sign_projections (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (hsum : (∑ i, e i)=1)
    (ν : I → ℝ) (hν : ∀ i, ν i≠0) :
    IsStarProjection (positiveProjection e ν) ∧ IsStarProjection (negativeProjection e ν) ∧
      positiveProjection e ν+negativeProjection e ν=1 ∧
      positiveProjection e ν*negativeProjection e ν=0 := by
  classical
  refine ⟨sum_projection e he horth _,sum_projection e he horth _,?_,?_⟩
  · rw [positiveProjection,negativeProjection,Finset.sum_filter,Finset.sum_filter,
      ←Finset.sum_add_distrib,←hsum]
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_or_gt_of_ne (hν i) with hi | hi <;> simp [hi,not_lt_of_ge hi.le]
  · rw [positiveProjection,negativeProjection,Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro i hi
    rw [projection_sum e he horth]
    have hn : ¬ν i<0 := not_lt_of_ge (Finset.mem_filter.mp hi).2.le
    simp [hn]

lemma operator_norm_le (e : I → A) (he : ∀ i, IsStarProjection (e i)) (ν : I → ℝ) :
    ‖operator e ν‖≤∑ i, |ν i| := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,Real.norm_eq_abs]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (IsStarProjection.norm_le (e i) (he i)) (abs_nonneg (ν i))

end SynchronousBinary.FiniteSpectral
