import SynchronousBinary.Tsirelson.WeightedAtoms

/-! Section 18.1. Congruence on odd cycles applies to the actual optimization
problem: the tuple is rescaled and then rescaled back in the matrix quotient. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted
open MatrixAnalysis Filter

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable {n : ℕ} [NeZero n]

def weight (a w : Fin n → ℝ) (i : Fin n) := a i * a (i+1) * w i

def cost (τ : A →ₗ[ℂ] ℂ) (w : Fin n → ℝ) (X : Fin n → A) :=
  ∑ i, w i * (τ (X i * X (i+1))).re

def scale (a : Fin n → ℝ) (X : Fin n → A) (i : Fin n) := (a i:ℂ) • X i

omit [NeZero n] in
theorem scale_sa (a : Fin n → ℝ) {X : Fin n → A} (h : ∀ i, IsSelfAdjoint (X i)) (i : Fin n) :
    IsSelfAdjoint (scale a X i) := by
  change star (scale a X i) = _
  simp [scale, star_smul, (h i).star_eq]

omit [StarRing A] [StarModule ℂ A] [NeZero n] in
theorem scale_moment (a : Fin n → ℝ) (X : Fin n → A) (τ : A →ₗ[ℂ] ℂ)
    (i : Fin n) (k : ℕ) :
    (τ ((scale a X i)^k)).re = (a i)^k * (τ ((X i)^k)).re := by
  rw [scale, smul_pow, map_smul, smul_eq_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

omit [StarRing A] [StarModule ℂ A] in
theorem scale_cost (τ : A →ₗ[ℂ] ℂ) (w a : Fin n → ℝ) (X : Fin n → A) :
    cost τ w (scale a X) = cost τ (weight a w) X := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [scale, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, Complex.re_ofReal_mul,
    weight]
  ring

theorem weight_inv (a w : Fin n → ℝ) (ha : ∀ i, a i ≠ 0) :
    weight (fun i => (a i)⁻¹) (weight a w) = w := by
  funext i
  simp only [weight]
  field_simp [ha]

/-- For a fixed source, every tuple admits a matrix-limit tuple with all
one-variable moments unchanged and no greater weighted cost. -/
def Transfers (τ : A →ₗ[ℂ] ℂ) (w : Fin n → ℝ) : Prop :=
  ∀ X : Fin n → A, (∀ i, IsSelfAdjoint (X i)) →
    ∃ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k)
      (Y : Fin n → MatrixTracialQuotient d (hyperfilter ℕ : Filter ℕ)),
      (∀ i, IsSelfAdjoint (Y i)) ∧
      (∀ i (k : ℕ), (matrixUltratrace d hd (hyperfilter ℕ) ((Y i)^k)).re =
        (τ ((X i)^k)).re) ∧
      cost (matrixUltratraceLinear d hd (hyperfilter ℕ)) w Y ≤ cost τ w X

theorem transfer_scale (τ : A →ₗ[ℂ] ℂ) (w a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0)
    (h : Transfers τ w) : Transfers τ (weight a w) := by
  intro X hX
  obtain ⟨d,hd,Y,hY,hl,hc⟩ := h (scale a X) (scale_sa a hX)
  let σ := matrixUltratraceLinear d hd (hyperfilter ℕ)
  let b (i : Fin n) := (a i)⁻¹
  refine ⟨d,hd,scale b Y,scale_sa b hY,?_,?_⟩
  · intro i k
    change (σ ((scale b Y i)^k)).re = _
    have hh : (σ (Y i ^ k)).re = (τ (scale a X i ^ k)).re := hl i k
    rw [scale_moment, hh, scale_moment, ← mul_assoc, ← mul_pow,
      show b i * a i = 1 from inv_mul_cancel₀ (ha i), one_pow, one_mul]
  · rw [scale_cost, weight_inv _ _ ha, ← scale_cost]
    exact hc

theorem transfers_congr (τ : A →ₗ[ℂ] ℂ) (w a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0) :
    Transfers τ w ↔ Transfers τ (weight a w) := by
  refine ⟨transfer_scale τ w a ha, fun h => ?_⟩
  have h' := transfer_scale τ _ (fun i => (a i)⁻¹) (fun i => inv_ne_zero (ha i)) h
  rwa [weight_inv _ _ ha] at h'

theorem odd_transfer_iff (hn : Odd n) (τ : A →ₗ[ℂ] ℂ) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) :
    Transfers τ w ↔ Transfers τ (fun _ : Fin n => 1) := by
  obtain ⟨a, ha, h⟩ := odd_scaling hn w hw
  have he : weight a w = fun _ => 1 := funext h
  rw [transfers_congr τ w a (fun i => (ha i).ne'), he]

end SynchronousBinary.Tsirelson.Weighted
