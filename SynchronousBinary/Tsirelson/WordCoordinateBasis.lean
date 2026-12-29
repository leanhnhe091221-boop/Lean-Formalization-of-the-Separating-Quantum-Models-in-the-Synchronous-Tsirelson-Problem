import SynchronousBinary.Tsirelson.WordCoordinateMinor
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-! The two possibilities for the power coordinates of an unused-gap
tuple, and the elementary field test for a single ratio. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Finset

/-- A regular denominator stays regular after cancelling the gcd. -/
theorem parameter_reduced_fraction (ξ : GapVector) (x : ℝ) (hx : x ∈ parameterField ξ) :
    ∃ P Q : GapPolynomial, IsRelPrime P Q ∧ evReal ξ Q ≠ 0 ∧ evReal ξ P = x * evReal ξ Q := by
  let _ := UniqueFactorizationMonoid.toGCDMonoid GapPolynomial
  obtain ⟨A,B,hB,hA⟩ := parameter_fraction ξ x hx
  obtain ⟨P,Q,hP,hQ,h⟩ := _root_.extract_gcd A B
  rw [hQ,map_mul] at hB
  obtain ⟨hc,hq⟩ := mul_ne_zero_iff.mp hB
  refine ⟨P,Q,gcd_isUnit_iff_isRelPrime.mp h,hq,?_⟩
  apply mul_left_cancel₀ hc
  have hb := congrArg (evReal ξ) hQ
  rw [map_mul] at hb
  rw [← map_mul,← hP,hA,hb,mul_left_comm]

private theorem parameter_coeff_zero (ξ : GapVector) (a : parameterField ξ)
    (x : ℝ) (hx : x ∉ parameterField ξ) (ha : (a : ℝ) * x ∈ parameterField ξ) : a = 0 := by
  by_contra hn
  have hn' : (a : ℝ) ≠ 0 := fun h => hn (Subtype.ext h)
  exact hx (by simpa [hn'] using (parameterField ξ).div_mem ha a.property)

theorem dichotomy_ratio (ξ : GapVector) (x : ℝ) :
    LinearIndependent (parameterField ξ) ![(1:ℝ),x] ∨ x ∈ parameterField ξ := by
  by_cases hx : x ∈ parameterField ξ
  · exact .inr hx
  left
  apply Fintype.linearIndependent_iff.mpr
  intro b hb
  simp [Fin.sum_univ_two,Algebra.smul_def] at hb
  have h₁ : b 1 = 0 := parameter_coeff_zero ξ (b 1) x hx (by
    rw [eq_neg_of_add_eq_zero_right hb]
    exact (parameterField ξ).neg_mem (b 0).property)
  have h₀ : b 0 = 0 := Subtype.ext (by simpa [h₁] using hb)
  intro i
  fin_cases i <;> assumption

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- When every relation with coefficients in the field is constant,
any one unused value can be replaced by 1 to produce an independent family. -/
theorem independent_omitted (ξ : GapVector) (y : κ → ℝ)
    (h : ∀ c : κ → ℝ, (∀ i, c i ∈ parameterField ξ) →
      (∑ i, c i*y i) ∈ parameterField ξ → ∀ i j, c i = c j) (j : κ) :
    LinearIndependent (parameterField ξ) (omitted j y) := by
  apply Fintype.linearIndependent_iff.mpr
  intro b hb
  let c (i : κ) : ℝ := if i = j then 0 else (b i : ℝ)
  have hc (i : κ) : c i ∈ parameterField ξ := by
    by_cases hi : i = j
    · simp [c,hi]
    · rw [show c i = (b i : ℝ) from if_neg hi]
      exact (b i).property
  have he (i : κ) : b i • omitted j y i =
      c i * y i + (if i = j then (b j : ℝ) else 0) := by
    by_cases hi : i = j <;> simp [c,omitted,hi,Algebra.smul_def]
  simp only [he, sum_add_distrib, sum_ite_eq', mem_univ, if_true] at hb
  have hsum : (∑ i, c i * y i) ∈ parameterField ξ := by
    rw [eq_neg_of_add_eq_zero_left hb]
    exact (parameterField ξ).neg_mem (b j).property
  have hz (i : κ) : c i = 0 := by rw [h c hc hsum i j]; simp [c]
  intro i
  apply Subtype.ext
  by_cases hi : i = j
  · subst i
    simpa [hz] using hb
  · simpa [c,hi] using hz i


/-- The only possible dependence of the augmented tuple is the sum relation. -/
theorem dichotomy_unused [Nonempty κ] (ξ : GapVector) (y : κ → ℝ)
    (h : ∀ c : κ → ℝ, (∀ i, c i ∈ parameterField ξ) →
      (∑ i, c i*y i) ∈ parameterField ξ → ∀ i j, c i = c j) :
    LinearIndependent (parameterField ξ) (augmented y) ∨
      (∃ j, LinearIndependent (parameterField ξ) (omitted j y)) ∧ (∑ i, y i) ∈ parameterField ξ := by
  obtain ⟨j⟩ := ‹Nonempty κ›
  by_cases hy : (∑ i, y i) ∈ parameterField ξ
  · exact .inr ⟨⟨j,independent_omitted ξ y h j⟩,hy⟩
  left
  apply Fintype.linearIndependent_iff.mpr
  intro b hb
  rw [Fintype.sum_option] at hb
  let c : κ → ℝ := fun i => b (some i)
  have he : (b none : ℝ) + (∑ i, c i * y i) = 0 := by
    simpa [augmented,Algebra.smul_def,c] using hb
  have hsum : (∑ i, c i * y i) ∈ parameterField ξ := by
    rw [eq_neg_of_add_eq_zero_right he]
    exact (parameterField ξ).neg_mem (b none).property
  have hc (i : κ) := h c (fun k => (b (some k)).property) hsum i j
  have hj : b (some j) = 0 := by
    apply parameter_coeff_zero ξ _ _ hy
    have hmul : c j * ∑ i, y i = ∑ i, c i * y i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [hc i]
    rw [← hmul] at hsum
    exact hsum
  have hz (i : κ) : c i = 0 := by rw [hc i]; simp [c,hj]
  rintro (_|i)
  · exact Subtype.ext (by simpa [hz] using he)
  · exact Subtype.ext (hz i)

end SynchronousBinary.Tsirelson.Word
