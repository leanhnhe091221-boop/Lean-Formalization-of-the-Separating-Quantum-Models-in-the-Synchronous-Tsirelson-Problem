import SynchronousBinary.Tsirelson.SplitComparison

/-! The quadratic cancellation in the diagonal entries of a conjugation.
Here `r` is the rescaled difference of a unitary from the identity.
The argument works with trace second moments, without an operator norm
bound on this rescaled difference. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Matrix MatrixAnalysis Filter

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable {τ : A →ₗ[ℂ] ℂ}

def gram (τ : A →ₗ[ℂ] ℂ) (a : A) := (τ (star a * a)).re

omit [StarModule ℂ A] in
theorem mixed_bound (hp : ∀ a, 0 ≤ gram τ a)
    (hr : ∀ a, (τ (star a)).re = (τ a).re)
    {a b : A} {K : ℝ} (ha : gram τ a ≤ K) (hb : gram τ b ≤ K) :
    |(τ (star a * b)).re| ≤ K := by
  have hs := hr (star a * b)
  simp only [star_mul,star_star] at hs
  have h₁ := hp (a+b)
  have h₂ := hp (a-b)
  simp only [gram,star_add,star_sub,add_mul,mul_add,sub_mul,mul_sub,map_add,map_sub,
    Complex.add_re,Complex.sub_re] at h₁ h₂ ha hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The four pairings after using unitarity and cyclicity. -/
def remainder (Q D T r : A) :=
  r*Q*star r*T - r*star r*Q*T + (T*D - D*T)*star r

set_option maxHeartbeats 900000 in
theorem conjugation_error (ht : ∀ a b, τ (a*b) = τ (b*a)) (S D V T r : A) {t : ℝ}
    (hp : 0 < t) (hcomm : S*T=T*S)
    (hu : (1 + (t:ℂ) • r) * star (1 + (t:ℂ) • r) = 1)
    (he : S + (t:ℂ) • V =
       (1 + (t:ℂ) • r) * (S + (t:ℂ) • D) * star (1 + (t:ℂ) • r)) :
    (τ ((V-D)*T)).re = t * (τ (remainder (S + (t:ℂ) • D) D T r)).re := by
  let Q := S + (t:ℂ) • D
  have he' : S + (t:ℂ) • V = (1 + (t:ℂ) • r) * Q * star (1 + (t:ℂ) • r) := he
  have hu' := congrArg (fun a => τ (a*Q*T)) hu
  have hv' := congrArg (fun a => τ (a*T)) he'
  have hcyc : τ (Q*star r*T) = τ (star r*Q*T) + (t:ℂ) * τ ((T*D-D*T)*star r) := by
    rw [ht (Q*star r) T, ← mul_assoc T Q,ht (star r*Q) T, ← mul_assoc T (star r),
      ht (T*star r) Q, ← mul_assoc Q T]
    simp only [Q,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,map_add,map_sub,map_smul,
      smul_eq_mul,sub_mul,hcomm]
    ring
  have hq : τ (Q*T) = τ (S*T) + (t:ℂ) * τ (D*T) := by
    simp only [Q,add_mul,smul_mul_assoc,map_add,map_smul,smul_eq_mul]
  simp only [star_add,star_one,star_smul,Complex.star_def,Complex.conj_ofReal,add_mul,mul_add,
    mul_one,one_mul,smul_mul_assoc,mul_smul_comm,map_add,map_smul,smul_eq_mul] at hu' hv'
  have hh : τ ((V-D)*T) = (t:ℂ) * τ (remainder Q D T r) := by
    apply mul_left_cancel₀ (show (t:ℂ) ≠ 0 by exact_mod_cast hp.ne')
    simp only [remainder,sub_mul,map_sub,map_add] at hcyc ⊢
    linear_combination hv' + hu' + (t:ℂ) * hcyc + hq
  rw [hh,Complex.re_ofReal_mul]

/-- A common second-moment bound for the rescaled error and the products
used in trace Cauchy–Schwarz. -/
def Products (τ : A →ₗ[ℂ] ℂ) (Q D T r : A) (K : ℝ) : Prop :=
  gram τ r ≤ K ∧ gram τ (T*r) ≤ K ∧ gram τ (Q*r) ≤ K ∧
    gram τ (r*Q) ≤ K ∧ gram τ (T*D) ≤ K ∧ gram τ (D*T) ≤ K

omit [StarModule ℂ A] in
theorem remainder_bound (ht : ∀ a b, τ (a*b) = τ (b*a))
    (hp : ∀ a, 0 ≤ gram τ a) (hr : ∀ a, (τ (star a)).re = (τ a).re)
    {Q D T r : A} {K : ℝ} (hq : IsSelfAdjoint Q) (hT : IsSelfAdjoint T)
    (hc : Products τ Q D T r K) : |(τ (remainder Q D T r)).re| ≤ 4*K := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hc
  have ha := abs_le.mp (mixed_bound hp hr h₂ h₄)
  have hb := abs_le.mp (mixed_bound hp hr h₃ h₂)
  have hd := abs_le.mp (mixed_bound hp hr h₁ h₅)
  have he := abs_le.mp (mixed_bound hp hr h₁ h₆)
  have hA : τ (r*Q*star r*T) = τ (star (T*r)*(r*Q)) := by
    rw [star_mul,hT.star_eq,ht (star r*T) (r*Q),mul_assoc (r*Q)]
  have hB : τ (r*star r*Q*T) = τ (star (Q*r)*(T*r)) := by
    rw [star_mul,hq.star_eq, mul_assoc r (star r) Q, mul_assoc r,ht r]
    simp only [mul_assoc]
  rw [remainder,map_add,map_sub,hA,hB,ht (T*D-D*T),mul_sub,map_sub,
    Complex.add_re,Complex.sub_re,Complex.sub_re,abs_le]
  constructor <;> linarith

end SynchronousBinary.Tsirelson.Split
