import SynchronousBinary.Tsirelson.SplitDiagonal

/-! Section 5.1. Multiplication in tracial 2-norm is uniformly bounded by
a bound on all even marginal moments. This argument applies directly in a
matrix amplification of a tracial ultraproduct, with no choice of lifts. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split
set_option maxHeartbeats 800000

private lemma convex_sequence_bound (f : ℕ → ℝ) (C : ℝ) (h : ∀ n, f n ≤ C)
    (hd : ∀ n, f (n+1) - f n ≤ f (n+2) - f (n+1)) : f 1 ≤ f 0 := by
  have hstep (n : ℕ) : f 1 - f 0 ≤ f (n+1) - f n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (hd n)
  have hlin (n : ℕ) : (n:ℝ) * (f 1 - f 0) ≤ f n - f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ]; linarith only [ih, hstep n]
  by_contra! hgt
  obtain ⟨n,hn⟩ := exists_nat_gt ((C - f 0) / (f 1 - f 0))
  have := (div_lt_iff₀ (sub_pos.mpr hgt)).mp hn
  linarith only [this, hlin n, h n]

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {τ : A →ₗ[ℂ] ℂ}

omit [StarModule ℂ A] in
/-- The squared norms of Xⁿ b have nonnegative second differences and
are bounded by testing against b b*. Hence the first difference is nonpositive. -/
private theorem gram_unit_mul_le (ht : ∀ a b, τ (a*b) = τ (b*a))
    (hp : ∀ a, 0 ≤ gram τ a) {X : A} (hX : IsSelfAdjoint X)
    (hm : ∀ n : ℕ, (τ (X^(n+n))).re ≤ 1) (b : A) :
    gram τ (X*b) ≤ gram τ b := by
  let f (n : ℕ) := gram τ (X^n*b)
  let C := (1 + gram τ (b * star b))/2
  have hb (n : ℕ) : f n ≤ C := by
    let z := b * star b
    let Y := X^(n+n)
    have hz : star z = z := by simp [z]
    have hY : star Y = Y := (hX.pow _).star_eq
    have he : f n = (τ (Y*z)).re := by
      simp only [f, gram, star_mul, (hX.pow n).star_eq, Y, z, pow_add]
      rw [mul_assoc (star b), ht (star b)]
      simp only [mul_assoc]
    have h := hp (Y-z)
    simp only [gram, star_sub, hY, hz, sub_mul, mul_sub, map_sub, Complex.sub_re, ht z Y] at h
    have hh : (τ (Y*Y)).re ≤ 1 := by rw [show Y*Y = X^((n+n)+(n+n)) from (pow_add _ _ _).symm]; exact hm _
    change f n ≤ (1 + gram τ z) / 2
    rw [gram,hz,he]
    linarith only [h,hh]
  have hd (n : ℕ) : f (n+1) - f n ≤ f (n+2) - f (n+1) := by
    have h := hp (X^(n+2)*b - X^n*b)
    have hc (i j : ℕ) : star (X^i*b) * (X^j*b) = star b * X^(i+j) * b := by
      rw [star_mul, (hX.pow _).star_eq, pow_add]
      simp only [mul_assoc]
    simp only [f,gram,star_sub,sub_mul,mul_sub,map_sub,Complex.sub_re,hc,
      show (n+2)+n = (n+1)+(n+1) by omega, show n+(n+2) = (n+1)+(n+1) by omega] at h ⊢
    linarith only [h]
  simpa only [f,pow_one,pow_zero,one_mul] using convex_sequence_bound f C hb hd

theorem gram_real_smul (τ : A →ₗ[ℂ] ℂ) (t : ℝ) (X : A) :
    gram τ ((t:ℂ) • X) = t^2 * gram τ X := by
  simp only [gram,star_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,mul_smul_comm,
    map_smul,smul_eq_mul,Complex.re_ofReal_mul]
  ring

/-- Uniform tracial multiplication bound from an even moment bound. -/
theorem gram_power_mul_le (ht : ∀ a b, τ (a*b) = τ (b*a))
    (hp : ∀ a, 0 ≤ gram τ a) {X : A} (hX : IsSelfAdjoint X)
    {L : ℝ} (hL : 0 < L) (hm : ∀ n : ℕ, (τ (X^(n+n))).re ≤ L^(n+n)) (b : A) :
    gram τ (X*b) ≤ L^2 * gram τ b := by
  let Z := ((L⁻¹:ℝ):ℂ) • X
  have hz : IsSelfAdjoint Z := by
    change star Z = Z
    simp [Z,star_smul,hX.star_eq]
  have hb (n : ℕ) : (τ (Z^(n+n))).re ≤ 1 := by
    unfold Z
    rw [smul_pow,map_smul,smul_eq_mul, ← Complex.ofReal_pow,Complex.re_ofReal_mul,inv_pow,
      inv_mul_le_iff₀ (pow_pos hL _), mul_one]
    exact hm n
  have h := gram_unit_mul_le ht hp hz hb b
  unfold Z at h
  rw [smul_mul_assoc,gram_real_smul, inv_pow, inv_mul_le_iff₀ (pow_pos hL _)] at h
  exact h

omit [StarModule ℂ A] in
theorem gram_star (ht : ∀ a b, τ (a*b) = τ (b*a)) (a : A) :
    gram τ (star a) = gram τ a := by rw [gram,gram,star_star,ht]

omit [StarModule ℂ A] in
theorem gram_sum_le (hp : ∀ a, 0 ≤ gram τ a) (a b : A) :
    gram τ (a+b) ≤ 2*(gram τ a + gram τ b) := by
  have h := hp (a-b)
  simp only [gram,star_sub,star_add,sub_mul,mul_sub,add_mul,mul_add,map_add,map_sub,
    Complex.add_re,Complex.sub_re] at h ⊢
  linarith only [h]

end SynchronousBinary.Tsirelson.Split
