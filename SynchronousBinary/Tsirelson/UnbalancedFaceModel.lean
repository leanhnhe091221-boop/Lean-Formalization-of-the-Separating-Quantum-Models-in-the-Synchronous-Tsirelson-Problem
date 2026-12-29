import SynchronousBinary.Tsirelson.Definitions
import SynchronousBinary.Tsirelson.NonclosureFinite
import SynchronousBinary.NormalTracialMomentModels
import SynchronousBinary.ProjectionCornerDefinitions
import SynchronousBinary.AmplifiedTracialPairing

/-! Section 3.6. The scalar-sum recursion works in an algebraic corner with
a positive normalized trace. Its moments belong to D(4) by word-state realization. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open scoped ComplexOrder
open TracialWords FourWordSpan
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

structure ScalarQuad (a : ℝ) (t : Fin 4 → ℝ) where
  A : Type
  [ring : Ring A]
  [starRing : StarRing A]
  [algebra : Algebra ℂ A]
  [module : StarModule ℂ A]
  τ : A →ₗ[ℂ] ℂ
  unit : τ 1 = 1
  cyclic : ∀ x y, τ (x*y) = τ (y*x)
  adj : ∀ x, τ (star x) = star (τ x)
  positive : ∀ x, 0 ≤ (τ (star x*x)).re
  P : Fin 4 → A
  proj : ∀ i, IsStarProjection (P i)
  total : ∑ i, P i = (a : ℂ) • 1
  diag : ∀ i, (τ (P i)).re = t i

attribute [instance] ScalarQuad.ring ScalarQuad.starRing ScalarQuad.algebra ScalarQuad.module

namespace ScalarQuad
variable {a : ℝ} {t : Fin 4 → ℝ} (r : ScalarQuad a t)
include r

theorem sum_diag : ∑ i, t i = a := by
  simp only [← r.diag, ← Complex.re_sum, ← map_sum, r.total, map_smul,
    r.unit, smul_eq_mul, mul_one, Complex.ofReal_re]

theorem diag_nonneg (i : Fin 4) : 0 ≤ t i := by
  simpa only [(r.proj i).isSelfAdjoint.star_eq, (r.proj i).isIdempotentElem.eq, r.diag]
    using r.positive (r.P i)

def complement (s : ScalarQuad a t) : ScalarQuad (4-a) (fun i => 1-t i) where
  A := s.A
  τ := s.τ
  unit := s.unit
  cyclic := s.cyclic
  adj := s.adj
  positive := s.positive
  P i := 1 - s.P i
  proj i := (s.proj i).one_sub
  total := by
    rw [Finset.sum_sub_distrib, s.total, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rw [sub_smul, ← Nat.cast_smul_eq_nsmul ℂ]
    norm_num
  diag i := by simp [s.unit, s.diag]

theorem diag_le (i : Fin 4) : t i ≤ 1 := sub_nonneg.mp (r.complement.diag_nonneg i)

theorem schwarz (x : r.A) : ‖r.τ x‖ ^ 2 ≤ (r.τ (star x*x)).re := by
  have h := r.positive (x - r.τ x • (1 : r.A))
  simp only [star_sub, star_smul, star_one, sub_mul, mul_sub, mul_smul_comm,
    smul_mul_assoc, mul_one, one_mul, map_sub, map_smul, r.adj, r.unit, smul_eq_mul,
    Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at h
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  linarith

theorem word_square (w : List (Fin 4)) :
    (r.τ (star (wordValue r.P w) * wordValue r.P w)).re ≤ 1 := by
  induction w with
  | nil => simp [wordValue, r.unit]
  | cons i w ih =>
    let x := wordValue r.P w
    have h := r.positive ((1-r.P i)*x)
    rw [star_mul, ← mul_assoc, mul_assoc (star x), (r.proj i).one_sub.isSelfAdjoint.star_eq,
      (r.proj i).one_sub.isIdempotentElem.eq, mul_sub, mul_one, sub_mul, map_sub,
      Complex.sub_re] at h
    change (r.τ (star (r.P i * x) * (r.P i * x))).re ≤ 1
    rw [star_mul, ← mul_assoc, mul_assoc (star x), (r.proj i).isSelfAdjoint.star_eq,
      (r.proj i).isIdempotentElem.eq]
    exact (sub_nonneg.mp h).trans ih

theorem word_state : IsTracialWordState (fun w => r.τ (wordValue r.P w)) := by
  constructor
  · simpa [wordValue] using r.unit
  · intro w
    rw [wordValue_reverse r.P (fun i => (r.proj i).isSelfAdjoint), r.adj]
  · intro u v
    simp only [wordValue_append, r.cyclic]
  · intro u v i
    simp only [wordValue_append]
    simp [wordValue,(r.proj i).isIdempotentElem.eq]
  · intro p
    have he : pairing (fun w => r.τ (wordValue r.P w)) p p =
        r.τ (star (polynomialEval r.P p) * polynomialEval r.P p) := by
      simp [pairing,polynomialEval,Finsupp.linearCombination_apply,Finsupp.sum,
        wordValue_append,wordValue_reverse r.P (fun i => (r.proj i).isSelfAdjoint),star_sum,
        star_smul, Finset.sum_mul,Finset.mul_sum,smul_eq_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro u _
      ring
    rw [he]
    exact r.positive _
  · intro w
    have h := (r.schwarz (wordValue r.P w)).trans (r.word_square w)
    nlinarith

theorem moments :
    ∃ m ∈ D 4, (∀ i, m i i = t i) ∧ ∑ i, ∑ j, m i j = a^2 := by
  let m : Moments (Fin 4) := fun i j => (r.τ (r.P i * r.P j)).re
  refine ⟨m,?_,?_,?_⟩
  · unfold D
    rw [normal_tracial_moment_set_eq]
    refine ⟨_,r.word_state,?_⟩
    funext i j
    simp [wordMoments,wordValue,m]
  · intro i
    rw [show m i i = (r.τ (r.P i*r.P i)).re from rfl, (r.proj i).isIdempotentElem.eq, r.diag]
  · simp only [m, ← Complex.re_sum, ← map_sum, ← Finset.sum_mul_sum, r.total,
      smul_mul_assoc, one_mul, map_smul, r.unit, smul_eq_mul, mul_one, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sq]

omit r in
def ofNormal {m : Moments (Fin 4)} (R : NormalTracialRealization m)
    (hdiag : ∑ i, m i i = a) (hsum : ∑ i, ∑ j, m i j = a^2) :
    ScalarQuad a (fun i => m i i) where
  A := R.algebra.toStarSubalgebra
  τ := R.trace.toLinearMap
  unit := R.normalized
  cyclic := R.cyclic
  adj := fun x => map_star R.trace x
  positive := fun x => (Complex.nonneg_iff.mp (R.trace.map_nonneg (star_mul_self_nonneg x))).1
  P := R.projections
  proj := R.isProjection
  total := scalar_sum_of_variance_zero R hdiag hsum
  diag i := by rw [R.moments, (R.isProjection i).isIdempotentElem.eq]; rfl

end ScalarQuad
end SynchronousBinary.Tsirelson
