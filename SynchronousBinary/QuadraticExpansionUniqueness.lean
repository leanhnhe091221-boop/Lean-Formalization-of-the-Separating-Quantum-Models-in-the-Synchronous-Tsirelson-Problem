import Mathlib.Tactic

/-! The quadratic coefficient of a two-sided cubic-error expansion is unique.
The two linear coefficients need not be identified first. -/
namespace SynchronousBinary

lemma quadratic_coefficient_le (f : ℝ → ℝ) (a b₁ b₂ q₁ q₂ C₁ C₂ r₁ r₂ : ℝ)
    (hr₁ : 0<r₁) (hr₂ : 0<r₂)
    (h₁ : ∀ t, |t|<r₁ → |f t-(a+t*b₁+t^2*q₁)|≤C₁*|t|^3)
    (h₂ : ∀ t, |t|<r₂ → |f t-(a+t*b₂+t^2*q₂)|≤C₂*|t|^3) : q₁≤q₂ := by
  by_contra hn
  have hq : 0<q₁-q₂ := sub_pos.mpr (lt_of_not_ge hn)
  let K := |C₁|+|C₂|+1
  have hK : 0<K := by dsimp [K]; positivity
  obtain ⟨t,ht,hs⟩ := exists_between (lt_min hr₁ (lt_min hr₂ (div_pos hq hK)))
  have ht₁ : t<r₁ := lt_of_lt_of_le hs (min_le_left _ _)
  have hti : t<min r₂ ((q₁-q₂)/K) := lt_of_lt_of_le hs (min_le_right _ _)
  have ht₂ : t<r₂ := lt_of_lt_of_le hti (min_le_left _ _)
  have htk : t<(q₁-q₂)/K := lt_of_lt_of_le hti (min_le_right _ _)
  have hsmall : (C₁+C₂)*t<q₁-q₂ := by
    have hc : C₁+C₂≤K := by dsimp [K]; linarith [le_abs_self C₁,le_abs_self C₂]
    have hm := (lt_div_iff₀ hK).mp htk
    exact (mul_le_mul_of_nonneg_right hc ht.le).trans_lt (by nlinarith)
  have hp₁ := abs_le.mp (h₁ t (by rwa [abs_of_pos ht]))
  have hm₁ := abs_le.mp (h₁ (-t) (by rwa [abs_neg,abs_of_pos ht]))
  have hp₂ := abs_le.mp (h₂ t (by rwa [abs_of_pos ht]))
  have hm₂ := abs_le.mp (h₂ (-t) (by rwa [abs_neg,abs_of_pos ht]))
  simp only [abs_neg,abs_of_pos ht,neg_sq] at hp₁ hm₁ hp₂ hm₂
  have he : (q₁-q₂)*t^2≤((C₁+C₂)*t)*t^2 := by
    nlinarith [hp₁.1,hm₁.1,hp₂.2,hm₂.2]
  exact (not_lt_of_ge he) (mul_lt_mul_of_pos_right hsmall (sq_pos_of_pos ht))

theorem quadratic_expansion_unique (f : ℝ → ℝ) (a b₁ b₂ q₁ q₂ C₁ C₂ r₁ r₂ : ℝ)
    (hr₁ : 0<r₁) (hr₂ : 0<r₂)
    (h₁ : ∀ t, |t|<r₁ → |f t-(a+t*b₁+t^2*q₁)|≤C₁*|t|^3)
    (h₂ : ∀ t, |t|<r₂ → |f t-(a+t*b₂+t^2*q₂)|≤C₂*|t|^3) : q₁=q₂ := by
  exact le_antisymm (quadratic_coefficient_le f a b₁ b₂ q₁ q₂ C₁ C₂ r₁ r₂ hr₁ hr₂ h₁ h₂)
    (quadratic_coefficient_le f a b₂ b₁ q₂ q₁ C₂ C₁ r₂ r₁ hr₂ hr₁ h₂ h₁)

end SynchronousBinary
