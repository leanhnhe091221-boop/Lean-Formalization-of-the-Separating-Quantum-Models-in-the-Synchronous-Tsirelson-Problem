import Mathlib.Algebra.Order.Star.Real
import SynchronousBinary.Tsirelson.ResponseAlgebra
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

/-! Lemma 12.2. Stationarity against real symmetric tangent tuples
forces each ambient gradient to commute with its own physical reflection. -/

set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open Matrix Response

theorem commute_of_stationary {d : ℕ} (S G : Fin 4 → Matrix (Fin d) (Fin d) ℝ)
    (hs : ∀ i, (S i)ᵀ = S i ∧ S i * S i = 1) (hg : ∀ i, (G i)ᵀ = G i)
    (hstat : ∀ W : Fin 4 → Matrix (Fin d) (Fin d) ℝ,
      (∀ i, (W i)ᵀ = W i ∧ S i * W i + W i * S i = 0) →
      (∑ i, trace (G i * W i)) = 0) (i : Fin 4) : Commute (G i) (S i) := by
  let Y := bracket (S i) (G i)
  have hy : Yᵀ = -Y := by
    simp only [Y,bracket,transpose_sub,transpose_mul,(hs i).1,hg,neg_sub]
  let W := fun j : Fin 4 => if j = i then bracket Y (S i) else 0
  have hw (j) : (W j)ᵀ = W j ∧ S j * W j + W j * S j = 0 := by
    by_cases hj : j = i
    · subst j
      simp only [W,↓reduceIte]
      constructor
      · simp only [bracket,transpose_sub,transpose_mul,(hs i).1,hy,mul_neg,neg_mul]
        abel
      · unfold bracket
        linear_combination (norm := noncomm_ring) Y * (hs i).2 - (hs i).2 * Y
    · simp [W,hj]
  have h : trace (G i * bracket Y (S i)) = 0 := by
    simpa [W,mul_ite,apply_ite trace] using hstat W hw
  have htr : trace (Y*Y) = 0 :=
    (trace_bracket (Matrix.traceLinearMap (Fin d) ℝ ℝ) Matrix.trace_mul_comm
      (G i) Y (S i)).symm.trans h
  have hz : trace (Y * Yᴴ) = 0 := by
    rw [show Yᴴ = -Y by simpa using hy, mul_neg,trace_neg,htr,neg_zero]
  exact (sub_eq_zero.mp (trace_mul_conjTranspose_self_eq_zero_iff.mp hz)).symm

end SynchronousBinary.Tsirelson.GlobalCritical
