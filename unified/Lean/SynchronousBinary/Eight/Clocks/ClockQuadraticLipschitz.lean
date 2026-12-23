import SynchronousBinary.Shared.Projections.DiagonalQuadraticLipschitz
import SynchronousBinary.Eight.Clocks.ClockDiagonalCoefficient

/-! The clock coefficient perturbation bound, with no dimension factor. -/
noncomputable section
namespace SynchronousBinary.ClockTrace
open MatrixSpectral
open scoped ComplexOrder BigOperators
variable {I A : Type*} [Fintype I] [DecidableEq I]
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [Fintype I] [DecidableEq I] in
lemma levels_gap (γ c : ℝ) (hγ : 0<γ) (hc : 0<c)
    (x : I → ℝ) (hx : ∀ i, c≤x i) :
    ∀ i j, 0<levels γ x i → levels γ x j<0 → (γ+1)*c≤levels γ x i-levels γ x j := by
  have hp (i : I) : 0<x i := hc.trans_le (hx i)
  intro i j hi hj
  cases i with
  | inl i =>
    cases j with
    | inl j => exact (not_lt_of_ge (mul_pos hγ (hp j)).le hj).elim
    | inr j =>
      change (γ+1)*c≤γ*x i- -x j
      nlinarith [mul_le_mul_of_nonneg_left (hx i) hγ.le,hx j]
  | inr i => exact (not_lt_of_ge (neg_nonpos.mpr (hp i).le) hi).elim

theorem clock_quadratic_lipschitz (ρ : A →ₚ[ℂ] ℂ) (γ c : ℝ)
    (hγ : 0<γ) (hc : 0<c) (x : I → ℝ) (hx : ∀ i, c≤x i)
    (X Y : Matrix (I ⊕ I) (I ⊕ I) A) :
    |ClockPartition.quadratic ρ γ x X-ClockPartition.quadratic ρ γ x Y|≤
      (matrixTraceNorm ρ X+matrixTraceNorm ρ Y)/((γ+1)*c)*matrixTraceNorm ρ (X-Y) := by
  have h := diagonalQuadratic_lipschitz ρ (levels γ x) ((γ+1)*c)
    (mul_pos (by linarith) hc) (levels_gap γ c hγ hc x hx) X Y
  simpa only [diagonalQuadratic_levels ρ γ hγ x (fun i => hc.trans_le (hx i))] using h

theorem clock_projection_coefficient_error (ρ : A →ₚ[ℂ] ℂ) (c : ℝ) (hc : 0<c)
    (x : I → ℝ) (hx : ∀ i, c≤x i)
    (X Y : Matrix (I ⊕ I) (I ⊕ I) A)
    (hX : IsStarProjection X) (hY : IsStarProjection Y)
    (htX : (∑ i, ρ (X i i))=1) (htY : (∑ i, ρ (Y i i))=1) :
    |ClockPartition.quadratic ρ 256 x X-ClockPartition.quadratic ρ 256 x Y|≤
      2/(257*c)*matrixTraceNorm ρ (X-Y) := by
  have h := clock_quadratic_lipschitz ρ 256 c (by norm_num) hc x hx X Y
  simpa only [matrixTraceNorm_projection ρ X hX htX,matrixTraceNorm_projection ρ Y hY htY,
    show (1:ℝ)+1=2 by norm_num,show (256:ℝ)+1=257 by norm_num] using h

end SynchronousBinary.ClockTrace
