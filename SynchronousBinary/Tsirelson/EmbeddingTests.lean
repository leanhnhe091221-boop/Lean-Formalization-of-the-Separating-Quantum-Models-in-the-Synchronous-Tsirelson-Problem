import SynchronousBinary.Tsirelson.EmbeddingCriterion
import SynchronousBinary.AmplifiedTracialPairing

/-! §17. The scalar inequality in Theorem 1.2.

For tracial moments of projections the complex norm is the absolute value
of the real part and the upper triangle determines the entire array. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

namespace SynchronousBinary.Tsirelson
open MatrixAnalysis
open scoped ComplexOrder ComplexConjugate

/-- The complex inequality on the upper triangle, including the diagonal. -/
def PairwiseAmplificationTest {A : Type*} [Ring A] [StarRing A] (τ : A → ℂ) (m : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ P : Fin m → Matrix (Fin k) (Fin k) A,
    (∀ i, IsStarProjection (P i)) → ∀ ε : ℝ, 0 < ε →
      ∃ d : ℕ, 0 < d ∧ ∃ Q : Fin m → Matrix (Fin d) (Fin d) ℂ, (∀ i, IsStarProjection (Q i)) ∧
        ∀ i j, i ≤ j →
          ‖(∑ l, τ ((P i * P j) l l)) / k - Matrix.trace (Q i * Q j) / (d : ℂ)‖ < ε

theorem ConnesEmbeddable.pairwise {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {τ : A → ℂ} (h : ConnesEmbeddable τ) (m : ℕ) : PairwiseAmplificationTest τ m := by
  intro k hk P hp ε hε
  obtain ⟨d,hd,Q,hq,he⟩ := h.approximate hk P hp ε hε
  exact ⟨d,hd,Q,hq,fun i j _ => he i j⟩

section

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b) = τ (b*a))
    {k : ℕ}

include htr

omit [StarOrderedRing A] in
private theorem cyclic_pair (X Y : Matrix (Fin k) (Fin k) A) :
    (∑ l, τ ((X * Y) l l)) = ∑ l, τ ((Y * X) l l) :=
  amplified_trace_cyclic τ.toLinearMap.toAddMonoidHom htr _ _

private theorem real_pair {X Y : Matrix (Fin k) (Fin k) A}
    (hx : IsStarProjection X) (hy : IsStarProjection Y) :
    star ((∑ l, τ ((X * Y) l l)) / k) = (∑ l, τ ((X * Y) l l)) / k := by
  have he : star (∑ l, τ ((X * Y) l l)) = ∑ l, τ ((star (X * Y)) l l) := by
    simp only [star_sum, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, map_star]
  rw [star_div₀, star_natCast, he, star_mul, hx.isSelfAdjoint.star_eq,
    hy.isSelfAdjoint.star_eq,cyclic_pair τ htr]

private theorem norm_pair {X Y : Matrix (Fin k) (Fin k) A}
    (hx : IsStarProjection X) (hy : IsStarProjection Y)
    {d : ℕ} {R S : CMatrix d} (hr : IsStarProjection R) (hs : IsStarProjection S) :
    ‖(∑ l, τ ((X * Y) l l)) / k - Matrix.trace (R * S) / (d : ℂ)‖ =
    |((∑ l, τ ((X * Y) l l)) / k).re - (Matrix.trace (R*S)).re / d| := by
  let z := (∑ l, τ ((X * Y) l l)) / k - normalizedTrace (R * S)
  have hz : star z = z := by
    unfold z
    rw [star_sub, real_pair τ htr hx hy, ←normalizedTrace_star,star_mul,
      hs.isSelfAdjoint.star_eq,hr.isSelfAdjoint.star_eq, normalizedTrace_mul_comm S R]
  have he : ‖z‖ = |z.re| := by
    calc
      _ = ‖(z.re : ℂ)‖ := congrArg norm (Complex.conj_eq_iff_re.mp hz).symm
      _ = _ := by rw [Complex.norm_real,Real.norm_eq_abs]
  simpa only [z,normalizedTrace,Complex.sub_re,Complex.div_natCast_re] using he

theorem amplificationTest_iff_pairwise (m : ℕ) :
    AmplificationTest τ m ↔ PairwiseAmplificationTest τ m := by
  constructor
  · intro h k hk P hp ε hε
    obtain ⟨_,⟨d,hd,Q,hq,rfl⟩,he⟩ := h k hk P hp ε hε
    have hq' (i) : IsStarProjection (Q i) := ⟨(hq i).1,(hq i).2⟩
    refine ⟨d,hd,Q,hq',fun i j _ => ?_⟩
    rw [norm_pair τ htr (hp i) (hp j) (hq' i) (hq' j)]
    exact he i j
  · intro h k hk P hp ε hε
    obtain ⟨d,hd,Q,hq,he⟩ := h k hk P hp ε hε
    refine ⟨matrixMoments Q,⟨d,hd,Q,fun i => ⟨(hq i).isIdempotentElem.eq,
      (hq i).isSelfAdjoint.star_eq⟩,rfl⟩,fun i j => ?_⟩
    unfold matrixMoments
    rw [← norm_pair τ htr (hp i) (hp j) (hq i) (hq j)]
    rcases le_total i j with hij | hji
    · exact he i j hij
    · rw [cyclic_pair τ htr (P i), Matrix.trace_mul_comm]
      exact he j i hji

end

end SynchronousBinary.Tsirelson

