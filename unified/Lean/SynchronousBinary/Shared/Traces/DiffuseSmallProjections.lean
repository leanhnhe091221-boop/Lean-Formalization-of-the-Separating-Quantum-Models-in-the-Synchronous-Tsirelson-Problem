import SynchronousBinary.Shared.Traces.DiffuseTraceDefinitions
import Mathlib.Algebra.Order.Archimedean.Basic

/-! In a diffuse algebra, repeated splitting produces a nonzero projection of arbitrarily small trace. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.VonNeumannProjection
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma projection_nonneg (M : VonNeumannAlgebra H) (P : M.toStarSubalgebra)
    (hP : IsStarProjection P) : 0≤P := (hP.map M.toStarSubalgebra.subtype).nonneg

lemma projection_mul_of_le (M : VonNeumannAlgebra H) (P Q : M.toStarSubalgebra)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (h : P≤Q) : P*Q=P := by
  apply Subtype.ext
  exact ((hP.map M.toStarSubalgebra.subtype).le_iff_mul_eq_left
    (hQ.map M.toStarSubalgebra.subtype)).mp h

lemma projection_sub (M : VonNeumannAlgebra H) (P Q : M.toStarSubalgebra)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (h : Q≤P) : IsStarProjection (P-Q) :=
  hQ.sub_of_mul_eq_left hP (projection_mul_of_le M Q P hQ hP h)

lemma projection_trace_nonneg (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (P : M.toStarSubalgebra) (hP : IsStarProjection P) : 0≤(τ P).re :=
  (Complex.nonneg_iff.mp (τ.map_nonneg (projection_nonneg M P hP))).1

lemma exists_half_trace_subprojection (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (hdiff : Diffuse M)
    (P : M.toStarSubalgebra) (hP : IsStarProjection P) (hne : P≠0) :
    ∃ Q : M.toStarSubalgebra, IsStarProjection Q ∧ Q≤P ∧ Q≠0 ∧ (τ Q).re≤(τ P).re/2 := by
  obtain ⟨Q,hQ,hQP,hQ0,hQPne⟩ := hdiff P hP hne
  by_cases h : (τ Q).re≤(τ P).re/2
  · exact ⟨Q,hQ,hQP,hQ0,h⟩
  · refine ⟨P-Q,projection_sub M P Q hP hQ hQP,sub_le_self _ (projection_nonneg M Q hQ),sub_ne_zero.mpr hQPne.symm,?_⟩
    rw [map_sub,Complex.sub_re]
    linarith

lemma exists_small_subprojection (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (hdiff : Diffuse M)
    (P : M.toStarSubalgebra) (hP : IsStarProjection P) (hne : P≠0)
    (ε : ℝ) (hε : 0<ε) :
    ∃ Q : M.toStarSubalgebra, IsStarProjection Q ∧ Q≤P ∧ Q≠0 ∧ (τ Q).re≤ε := by
  by_cases h : (τ P).re≤ε
  · exact ⟨P,hP,le_rfl,hne,h⟩
  have ht : 0<(τ P).re := lt_trans hε (lt_of_not_ge h)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hε ht) (show (1/2:ℝ)<1 by norm_num)
  have hi : ∀ n : ℕ, ∃ Q : M.toStarSubalgebra,
      IsStarProjection Q ∧ Q≤P ∧ Q≠0 ∧ (τ Q).re≤(1/2:ℝ)^n*(τ P).re := by
    intro n
    induction n with
    | zero => exact ⟨P,hP,le_rfl,hne,by simp⟩
    | succ n ih =>
      obtain ⟨Q,hQ,hQP,hQ0,hQt⟩ := ih
      obtain ⟨R,hR,hRQ,hR0,hRt⟩ := exists_half_trace_subprojection M τ hdiff Q hQ hQ0
      refine ⟨R,hR,hRQ.trans hQP,hR0,?_⟩
      rw [pow_succ]
      nlinarith
  obtain ⟨Q,hQ,hQP,hQ0,hQt⟩ := hi n
  exact ⟨Q,hQ,hQP,hQ0,hQt.trans ((lt_div_iff₀ ht).mp hn).le⟩

end SynchronousBinary.VonNeumannProjection
