import SynchronousBinary.Four.Approximation.FourCStarTrace
import SynchronousBinary.Shared.Projections.ProjectionTraceIdentities

/-! Equality of projection pair moments preserves real linear relations
when the target trace is faithful. -/
noncomputable section
namespace SynchronousBinary.ProjectionRelationTransfer
open scoped ComplexOrder
open FourGraded

variable {ι A B : Type*} [Fintype ι]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem real_gram_sum (τ : A →ₚ[ℂ] ℂ) (P : ι → A)
    (hP : ∀ i, IsSelfAdjoint (P i)) (c : ι → ℝ) :
    (τ (star (∑ i, c i • P i) * (∑ i, c i • P i))).re =
      ∑ i, ∑ j, c i * c j * (τ (P i * P j)).re := by
  change realTrace τ (star (∑ i, c i • P i) * (∑ i, c i • P i)) =
    ∑ i, ∑ j, c i * c j * realTrace τ (P i * P j)
  simp only [star_sum, star_smul, star_trivial, (hP _).star_eq,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, smul_eq_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem linear_relation_transfer (τ : A →ₚ[ℂ] ℂ) (σ : B →ₚ[ℂ] ℂ)
    (hfaith : ∀ x : B, σ (star x * x) = 0 → x = 0)
    (P : ι → A) (Q : ι → B)
    (hP : ∀ i, IsSelfAdjoint (P i)) (hQ : ∀ i, IsSelfAdjoint (Q i))
    (hm : ∀ i j, (σ (Q i * Q j)).re = (τ (P i * P j)).re)
    (c : ι → ℝ) (hzero : (∑ i, c i • P i) = 0) :
    (∑ i, c i • Q i) = 0 := by
  apply realTrace_faithful σ hfaith
  change (σ (star (∑ i, c i • Q i) * (∑ i, c i • Q i))).re = 0
  have h := real_gram_sum τ P hP c
  rw [hzero] at h
  simp only [star_zero, zero_mul, map_zero, Complex.zero_re] at h
  rw [real_gram_sum σ Q hQ c]
  simpa only [hm] using h.symm

theorem affine_relation_transfer (τ : A →ₚ[ℂ] ℂ) (σ : B →ₚ[ℂ] ℂ)
    (hτ : τ 1 = 1) (hσ : σ 1 = 1)
    (hfaith : ∀ x : B, σ (star x * x) = 0 → x = 0)
    (P : ι → A) (Q : ι → B)
    (hP : ∀ i, IsStarProjection (P i)) (hQ : ∀ i, IsStarProjection (Q i))
    (hm : ∀ i j, (σ (Q i * Q j)).re = (τ (P i * P j)).re)
    (r : ℝ) (c : ι → ℝ) (hzero : r • (1 : A) + (∑ i, c i • P i) = 0) :
    r • (1 : B) + (∑ i, c i • Q i) = 0 := by
  let P' : Option ι → A := fun i => i.elim 1 P
  let Q' : Option ι → B := fun i => i.elim 1 Q
  have hp (i : Option ι) : IsSelfAdjoint (P' i) := by
    cases i with
    | none => exact IsSelfAdjoint.one _
    | some i => exact (hP i).isSelfAdjoint
  have hq (i : Option ι) : IsSelfAdjoint (Q' i) := by
    cases i with
    | none => exact IsSelfAdjoint.one _
    | some i => exact (hQ i).isSelfAdjoint
  have hd (i : ι) : (σ (Q i)).re = (τ (P i)).re := by
    simpa only [(hP i).isIdempotentElem.eq, (hQ i).isIdempotentElem.eq] using hm i i
  have hm' (i j : Option ι) : (σ (Q' i * Q' j)).re = (τ (P' i * P' j)).re := by
    cases i <;> cases j <;> simp [P', Q', hτ, hσ, hd, hm]
  have h := linear_relation_transfer τ σ hfaith P' Q' hp hq hm'
    (fun i => i.elim r c)
  simpa only [Fintype.sum_option, Option.elim_none, Option.elim_some, P', Q'] using
    h (by simpa only [Fintype.sum_option, Option.elim_none, Option.elim_some, P'] using hzero)

theorem projection_mul_zero_of_real_trace_zero (σ : B →ₚ[ℂ] ℂ)
    (htr : ∀ x y : B, σ (x * y) = σ (y * x))
    (hfaith : ∀ x : B, σ (star x * x) = 0 → x = 0)
    (P Q : B) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hz : (σ (P * Q)).re = 0) : P * Q = 0 := by
  apply realTrace_faithful σ hfaith
  change (σ (star (P * Q) * (P * Q))).re = 0
  exact (congrArg Complex.re
    (OperatorTrace.projection_product_square_trace σ.toLinearMap.toAddHom htr P Q hP hQ)).trans hz

end SynchronousBinary.ProjectionRelationTransfer
