import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Complex.Basic

/-! Contractive normalized functionals cannot separate themselves from vector states. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
open ContinuousLinearMap
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A quadratic-form bound for a positive symmetric operator bounds its norm. -/
lemma norm_le_of_quadratic_bounds (T : H →L[ℂ] H) (hT : T.IsSymmetric)
    (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x, 0 ≤ (inner ℂ (T x) x).re ∧ (inner ℂ (T x) x).re ≤ c * ‖x‖^2) :
    ‖T‖ ≤ c := by
  rw [T.norm_eq_iSup_rayleighQuotient hT]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simpa [hx] using hc
  have hn : 0 < ‖x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  rw [rayleighQuotient, reApplyInnerSelf_apply, abs_div]
  change |(inner ℂ (T x) x).re| / |‖x‖^2| ≤ c
  rw [abs_of_nonneg (h x).1,
    abs_of_pos hn, div_le_iff₀ hn]
  exact (h x).2

/-- A normalized contraction obeys any common upper bound on quadratic forms. -/
theorem functional_le_of_quadratic_bound
    (φ : (H →L[ℂ] H) →L[ℂ] ℂ) (hφ : ∀ X, ‖φ X‖ ≤ ‖X‖) (h1 : φ 1 = 1)
    (T : H →L[ℂ] H) (hT : T.IsSymmetric) (c : ℝ)
    (hc : ∀ x, (inner ℂ (T x) x).re ≤ c * ‖x‖^2) :
    (φ T).re ≤ c := by
  let M : ℝ := ‖T‖ + |c| + 1
  let S : H →L[ℂ] H := T + (M : ℂ) • 1
  have hM : ‖T‖ ≤ M := by dsimp [M]; linarith [abs_nonneg c]
  have hr : 0 ≤ c + M := by
    dsimp [M]
    linarith [neg_abs_le c, norm_nonneg T]
  have hS : S.IsSymmetric := hT.add (LinearMap.IsSymmetric.smul (by simp) LinearMap.IsSymmetric.one)
  have hs (x : H) : (inner ℂ (S x) x).re = (inner ℂ (T x) x).re + M * ‖x‖^2 := by
    simp only [S, add_apply, smul_apply, inner_add_left, Complex.add_re]
    congr 1
    rw [inner_smul_left]
    simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  have hn : ‖S‖ ≤ c + M := norm_le_of_quadratic_bounds S hS _ hr fun x => by
    rw [hs]
    constructor
    · have hb := T.rayleighQuotient_le_norm x
      have hn : -(‖T‖ * ‖x‖^2) ≤ (inner ℂ (T x) x).re := by
        by_cases hx : x = 0
        · simp [hx]
        have hp : 0 < ‖x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
        have := (abs_le.mp hb).1
        rw [rayleighQuotient, reApplyInnerSelf_apply, le_div_iff₀ hp] at this
        change -‖T‖ * ‖x‖^2 ≤ (inner ℂ (T x) x).re at this
        linarith
      nlinarith [sq_nonneg ‖x‖, mul_le_mul_of_nonneg_right hM (sq_nonneg ‖x‖)]
    · nlinarith [hc x]
  have he : (φ S).re = (φ T).re + M := by simp [S, h1]
  have hh := (Complex.re_le_norm (φ S)).trans ((hφ S).trans hn)
  rw [he] at hh
  linarith

lemma quadratic_bound_of_unit_bound (T : H →L[ℂ] H) (c : ℝ)
    (hc : ∀ x, ‖x‖ = 1 → (inner ℂ (T x) x).re ≤ c) :
    ∀ x, (inner ℂ (T x) x).re ≤ c * ‖x‖^2 := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hi : T.rayleighQuotient x ∈ T.rayleighQuotient '' ({0}ᶜ : Set H) :=
    ⟨x, hx, rfl⟩
  rw [T.image_rayleigh_eq_image_rayleigh_sphere zero_lt_one] at hi
  obtain ⟨y, hy, he⟩ := hi
  have hyn : ‖y‖ = 1 := by simpa using hy
  have hq : T.rayleighQuotient x ≤ c := by
    rw [← he]
    simpa [rayleighQuotient, reApplyInnerSelf_apply, hyn] using hc y hyn
  have hp : 0 < ‖x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  exact (div_le_iff₀ hp).mp hq

end SynchronousBinary.GrowthAnalysis
