import SynchronousBinary.Tsirelson.SplitErrorPower

/-! Section 5.1. Uniform bounds for the four paired error terms in the
matrix-limit comparison. Only the rescaled unitary displacement is
estimated in 2-norm. The other bounds use the individual laws alone. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open MatrixAnalysis Filter
open Weighted (MQ utrace)
set_option maxHeartbeats 1000000

section
variable {A : Type*} [Ring A] [Algebra ℂ A] {τ : A →ₗ[ℂ] ℂ}
    {x y L : ℝ}

private theorem rotated_moment_bound (hn : x^2+y^2=1) {p q : A}
    (hp : ∀ n : ℕ, (τ (p^(n+n))).re ≤ L^(n+n))
    (hq : ∀ n : ℕ, (τ (q^(n+n))).re ≤ L^(n+n)) (n : ℕ) :
    (halfTrace τ ((rotated x y p q)^(n+n))).re ≤ L^(n+n) := by
  rw [mixture_moments τ hn, Complex.div_ofNat_re, Complex.add_re]
  linarith only [hp n,hq n]

private theorem scaled_moment_bound (hL : 0 < L) {a : A}
    (ha : ∀ n : ℕ, (τ (a^(n+n))).re ≤ L^(n+n))
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 2) (n : ℕ) :
    (τ (((u:ℂ) • a)^(n+n))).re ≤ (2*L)^(n+n) := by
  rw [smul_pow,map_smul,smul_eq_mul,← Complex.ofReal_pow,Complex.re_ofReal_mul,mul_pow]
  exact (mul_le_mul_of_nonneg_left (ha n) (pow_nonneg hu _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hu' _) (pow_nonneg hL.le _))

private theorem test_moment_bound (hn : x^2+y^2=1) (hL : 0 < L) {a : A}
    (ha : ∀ n : ℕ, (τ (a^(n+n))).re ≤ L^(n+n))
    {w : ℝ} (hw : w=1 ∨ w= -1) (n : ℕ) :
    (halfTrace τ ((test x y w a)^(n+n))).re ≤ (2*L)^(n+n) := by
  have he : test x y w a =
      rotated x y (((1+w : ℝ):ℂ) • a) (((1-w : ℝ):ℂ) • a) := by
    unfold test rotated
    congr 1
    · unfold mid
      push_cast
      module
    · unfold dif
      push_cast
      module
  rw [he]
  exact rotated_moment_bound hn
    (scaled_moment_bound hL ha (by rcases hw with rfl|rfl <;> norm_num)
      (by rcases hw with rfl|rfl <;> norm_num))
    (scaled_moment_bound hL ha (by rcases hw with rfl|rfl <;> norm_num)
      (by rcases hw with rfl|rfl <;> norm_num)) n

private theorem carrier_sq (hn : x^2+y^2=1) (s : ℝ) :
    carrier (A:=A) s x y * carrier s x y = (((s^2 : ℝ):ℂ)) • (1 : Half A) := by
  rw [carrier,rotateDiag_mul hn]
  simp only [mul_zero, zero_add, mul_smul_comm, mul_one, smul_smul, sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotateDiag]

variable [StarRing A] [StarModule ℂ A]

omit [StarModule ℂ A] in
private theorem gram_rotated_le {p q : A} (hn : x^2+y^2=1)
    (hs : IsSelfAdjoint (rotated x y p q))
    (hp : ∀ n : ℕ, (τ (p^(n+n))).re ≤ L^(n+n))
    (hq : ∀ n : ℕ, (τ (q^(n+n))).re ≤ L^(n+n)) :
    gram (halfTrace τ) (rotated x y p q) ≤ L^2 := by
  rw [gram, hs.star_eq, ← sq]
  exact rotated_moment_bound hn hp hq 1

private theorem gram_carrier_mul (σ : Half A →ₗ[ℂ] ℂ) (hn : x^2+y^2=1)
    (s : ℝ) (r : Half A) : gram σ (carrier s x y * r) = s^2 * gram σ r := by
  rw [gram,star_mul,(carrier_sa s x y).star_eq, mul_assoc, ← mul_assoc (carrier s x y),
    carrier_sq hn,smul_mul_assoc,one_mul,mul_smul_comm,map_smul,smul_eq_mul,Complex.re_ofReal_mul]
  rfl

end

/-- The constant is independent of the ultraproduct, the test label,
the sign of the test, the frame angle and the small parameter. -/
theorem split_products_bound (L H B : ℝ) (hL : 0 < L) (hH : 0 < H) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (p q a : MQ d)
      (r : Half (MQ d)) (s x y t w : ℝ),
      |s| ≤ B → x^2+y^2=1 → 0<t → t≤1 → (w=1 ∨ w= -1) →
      IsSelfAdjoint p → IsSelfAdjoint q → IsSelfAdjoint a →
      (∀ k : ℕ, (utrace d hd (p^(k+k))).re ≤ L^(k+k)) →
      (∀ k : ℕ, (utrace d hd (q^(k+k))).re ≤ L^(k+k)) →
      (∀ k : ℕ, (utrace d hd (a^(k+k))).re ≤ L^(k+k)) →
      gram (halfTrace (utrace d hd)) r ≤ H →
      Products (halfTrace (utrace d hd)) (carrier s x y + (t:ℂ) • rotated x y p q)
        (rotated x y p q) (test x y w a) r K := by
  let K := H + (2*L)^2*H + 2*(B^2*H + L^2*H) + (2*L)^2*L^2
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro d hd p q a r s x y t w hs hn ht ht' hw sp sq' sa hp hq ha hr
  let D := rotated x y p q
  let T := test x y w a
  let Q := carrier s x y + (t:ℂ) • D
  let σ := halfTrace (utrace d hd)
  have cyc : ∀ X Y, σ (X*Y) = σ (Y*X) :=
    half_cyclic _ (matrixUltratrace_mul_comm d hd (hyperfilter ℕ))
  have pos : ∀ X, 0 ≤ gram σ X := half_positive d hd
  have sD : IsSelfAdjoint D := rotated_sa sp sq' _ _
  have sT : IsSelfAdjoint T := test_sa _ _ _ sa
  have sQ : IsSelfAdjoint Q := by
    change star Q = Q
    simp [Q,star_smul,(carrier_sa (A:=MQ d) s x y).star_eq,sD.star_eq]
  have hD : gram σ D ≤ L^2 := gram_rotated_le hn sD hp hq
  have hDz (z) : gram σ (D*z) ≤ L^2 * gram σ z :=
    gram_power_mul_le cyc pos sD hL (rotated_moment_bound hn hp hq) z
  have hTz (z) : gram σ (T*z) ≤ (2*L)^2 * gram σ z :=
    gram_power_mul_le cyc pos sT (by positivity : 0 < 2*L)
      (test_moment_bound hn hL ha hw) z
  have hQz (z) (hz : gram σ z ≤ H) : gram σ (Q*z) ≤ 2*(B^2*H + L^2*H) := by
    unfold Q
    rw [add_mul, smul_mul_assoc]
    refine (gram_sum_le pos _ _).trans ?_
    rw [gram_carrier_mul σ hn,gram_real_smul]
    have hs' : s^2 ≤ B^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hs 2
    have ht2 : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.le ht' 2
    have hd' := (hDz z).trans (mul_le_mul_of_nonneg_left hz (sq_nonneg L))
    have he := mul_le_mul hs' hz (pos z) (sq_nonneg B)
    exact mul_le_mul_of_nonneg_left
      (add_le_add he ((mul_le_of_le_one_left (pos _) ht2).trans hd')) (by norm_num)
  have h₁ : 0 ≤ (2*L)^2*H := by positivity
  have h₂ : 0 ≤ 2*(B^2*H + L^2*H) := by positivity
  have h₃ : 0 ≤ (2*L)^2*L^2 := by positivity
  have k₀ : H ≤ K := by unfold K; linarith only [h₁,h₂,h₃]
  have k₁ : (2*L)^2*H ≤ K := by unfold K; linarith only [hH,h₂,h₃]
  have k₂ : 2*(B^2*H + L^2*H) ≤ K := by unfold K; linarith only [hH,h₁,h₃]
  have k₃ : (2*L)^2*L^2 ≤ K := by unfold K; linarith only [hH,h₁,h₂]
  have hTD := (hTz D).trans ((mul_le_mul_of_nonneg_left hD (sq_nonneg _)).trans k₃)
  refine ⟨hr.trans k₀, (hTz r).trans ((mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans k₁),
    (hQz r hr).trans k₂, ?_, hTD, ?_⟩
  · change gram σ (r*Q) ≤ K
    rw [← gram_star cyc (r*Q),star_mul,sQ.star_eq]
    exact (hQz (star r) ((gram_star cyc r).trans_le hr)).trans k₂
  · change gram σ (D*T) ≤ K
    rw [← gram_star cyc (D*T),star_mul,sD.star_eq,sT.star_eq]
    exact hTD

theorem split_products (L H : ℝ) (hL : 0 < L) (hH : 0 < H) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (p q a : MQ d)
      (r : Half (MQ d)) (x y t w : ℝ),
      x^2+y^2=1 → 0<t → t≤1 → (w=1 ∨ w= -1) →
      IsSelfAdjoint p → IsSelfAdjoint q → IsSelfAdjoint a →
      (∀ k : ℕ, (utrace d hd (p^(k+k))).re ≤ L^(k+k)) →
      (∀ k : ℕ, (utrace d hd (q^(k+k))).re ≤ L^(k+k)) →
      (∀ k : ℕ, (utrace d hd (a^(k+k))).re ≤ L^(k+k)) →
      gram (halfTrace (utrace d hd)) r ≤ H →
      Products (halfTrace (utrace d hd)) (carrier 1 x y + (t:ℂ) • rotated x y p q)
        (rotated x y p q) (test x y w a) r K := by
  obtain ⟨K,hK,h⟩ := split_products_bound L H 1 hL hH
  exact ⟨K,hK,fun d hd p q a r x y t w => h d hd p q a r 1 x y t w (by norm_num)⟩

end SynchronousBinary.Tsirelson.Split
