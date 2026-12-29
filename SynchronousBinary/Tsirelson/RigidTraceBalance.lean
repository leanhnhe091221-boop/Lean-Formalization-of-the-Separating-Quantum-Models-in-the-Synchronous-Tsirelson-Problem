import SynchronousBinary.Tsirelson.RigidTraceQuotient

/-! A rectangular Gram identity. The trace discrepancy of an approximate
matrix-unit column is quadratic in the two Gram defects. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid.LinearRepair
open scoped ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

def tr (τ : B →ₚ[ℂ] ℂ) (x : B) := (τ x).re
def sq (τ : B →ₚ[ℂ] ℂ) (x : B) := ‖τ.toPreGNS x‖^2

lemma sq_trace (τ : B →ₚ[ℂ] ℂ) (x : B) : sq τ x = tr τ (star x*x) := by
  simpa only [sq,tr,Complex.ofReal_re,← Complex.ofReal_pow,PositiveLinearMap.ofPreGNS_toPreGNS] using
    congrArg Complex.re (τ.preGNS_norm_sq (τ.toPreGNS x))

lemma sq_sub (τ : B →ₚ[ℂ] ℂ) {x p : B} (hx : IsSelfAdjoint x) (hp : IsStarProjection p)
    (hl : x*p=x) :
    sq τ (x-p) = sq τ x - 2*tr τ x + tr τ p := by
  have hr : p*x=x := by
    simpa only [star_mul,hx.star_eq,hp.isSelfAdjoint.star_eq] using congrArg star hl
  rw [sq_trace,sq_trace,star_sub,hx.star_eq,hp.isSelfAdjoint.star_eq,
    sub_mul,mul_sub,mul_sub,hl,hr,hp.isIdempotentElem.eq]
  simp only [tr,map_sub,Complex.sub_re]
  ring

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

lemma gram_row (τ : B →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (v : ι → B) :
    sq τ ((∑ i, v i * star (v i)) - 1) =
    (∑ i, ∑ j, sq τ (star (v i) * v j)) - 2*(∑ i, sq τ (v i)) + tr τ 1 := by
  have hx : IsSelfAdjoint (∑ i, v i * star (v i)) := by
    simp only [IsSelfAdjoint,star_sum,star_mul,star_star]
  have he (i j : ι) :
      τ ((v i * star (v i)) * (v j * star (v j))) =
      τ (star (star (v i)*v j)*(star (v i)*v j)) := by
    rw [star_mul,star_star,← mul_assoc, htr _ (star (v j))]
    simp only [mul_assoc]
  rw [sq_sub τ hx (IsStarProjection.one _) (mul_one _),sq_trace,hx.star_eq]
  simp only [Finset.sum_mul,Finset.mul_sum,tr,map_sum,Complex.re_sum,sq_trace,he,
    htr (v _) (star (v _))]
  rw [Finset.sum_comm]

lemma gram_column (τ : B →ₚ[ℂ] ℂ) (v : ι → B) (p : B)
    (hp : IsStarProjection p) (hvp : ∀ i, v i*p=v i) :
    (∑ i, ∑ j, sq τ (star (v i) * v j - if i=j then p else 0)) =
    (∑ i, ∑ j, sq τ (star (v i) * v j)) - 2*(∑ i, sq τ (v i)) +
      (Fintype.card ι:ℝ)*tr τ p := by
  have he (i j : ι) :
      sq τ (star (v i) * v j - if i=j then p else 0) =
      sq τ (star (v i)*v j) + (if i=j then tr τ p - 2*sq τ (v i) else 0) := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,if_pos rfl,sq_sub τ (IsSelfAdjoint.star_mul_self _) hp
        (by rw [mul_assoc,hvp]),sq_trace τ (v i)]
      ring
    rw [if_neg h,if_neg h,sub_zero,add_zero]
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

variable {n : ℕ}

lemma units_trace (τ : B →ₚ[ℂ] ℂ) (ht : ∀ a b, τ (a*b)=τ (b*a))
    {F : Site n → Site n → B} (hF : Rigid.MatrixUnits F) :
    tr τ 1 = (Fintype.card (Site n) : ℝ) * tr τ (F 0 0) := by
  have he (i : Site n) : τ (F i i) = τ (F 0 0) := by
    have h := ht (F i 0) (F 0 i)
    simpa only [hF.mul,if_true] using h
  rw [← hF.sum]
  simp only [tr,map_sum,he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]

theorem trace_balance (τ : B →ₚ[ℂ] ℂ) (ht : ∀ a b, τ (a*b)=τ (b*a))
    {F : Site n → Site n → B} (hF : Rigid.MatrixUnits F)
    (v : Site n → B) {p : B} (hp : IsStarProjection p) (hvp : ∀ i, v i*p=v i) :
    |tr τ p - tr τ (F 0 0)| ≤ sq τ ((∑ i, v i * star (v i))-1) +
      ∑ i, ∑ j, sq τ (star (v i)*v j - if i=j then p else 0) := by
  have hcard : (1:ℝ) ≤ (Fintype.card (Site n):ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card (Site n) from Fintype.card_pos)
  apply le_trans (le_mul_of_one_le_left (abs_nonneg _) hcard)
  rw [← abs_of_nonneg (show 0 ≤ (Fintype.card (Site n):ℝ) by positivity),← abs_mul]
  have h₁ := gram_row τ ht v
  rw [units_trace τ ht hF] at h₁
  have h₂ := gram_column τ v p hp hvp
  have hp₁ : 0 ≤ sq τ ((∑ i, v i * star (v i))-1) := sq_nonneg _
  have hp₂ : 0 ≤ ∑ i, ∑ j, sq τ (star (v i)*v j - if i=j then p else 0) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_le]
  constructor <;> linarith

end SynchronousBinary.Tsirelson.Rigid.LinearRepair
