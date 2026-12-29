import SynchronousBinary.Tsirelson.HornGrid
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Successive differences of nested orthogonal projections give an
orthogonal partition. We also record summation by parts on the grid. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open MatrixAnalysis
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {D d : ℕ}

/-- Discrete integration by parts from masses to tail probabilities. -/
theorem flag_summation {M : Type*} [AddCommGroup M] [Module ℝ M]
    (X : ℕ → M) (h0 : X 0 = 0) (w : Fin (D+1) → ℝ) :
    ∑ p : Fin D, (∑ a : Fin (D+1), if p.val < a.val then w a else 0) •
      (X (p.val+1) - X p.val) = ∑ a, w a • X a.val := by
  simp only [Finset.sum_smul,ite_smul,zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : (Finset.range D).filter (fun k => k < a.val) = Finset.range a.val := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < a.val then w a • (X (k+1) - X k) else 0),
    ← Finset.sum_filter,he,←Finset.smul_sum,Finset.sum_range_sub,h0,sub_zero]

/-- A matrix flag with exactly equidistant ranks. -/
structure Equidistant (D d : ℕ) (X : ℕ → CMatrix d) : Prop where
  zero : X 0 = 0
  top : X D = 1
  proj : ∀ k, IsStarProjection (X k)
  nested : ∀ {p q}, p ≤ q → X p * X q = X p
  rank : ∀ k, k ≤ D → (normalizedTrace (X k)).re = (k:ℝ)/D

namespace Equidistant
variable {X : ℕ → CMatrix d} (h : Equidistant D d X)
include h

lemma absorb {p q : ℕ} (hp : p ≤ q) : X q * X p = X p := by
  have he := congrArg star (h.nested hp)
  simpa only [star_mul,(h.proj _).isSelfAdjoint.star_eq] using he

lemma piece_proj (p : ℕ) : IsStarProjection (X (p+1) - X p) := by
  constructor
  · change (_ - _) * (_ - _) = _
    rw [sub_mul,mul_sub,mul_sub,(h.proj _).isIdempotentElem.eq,
      (h.proj _).isIdempotentElem.eq,h.nested (Nat.le_succ p),h.absorb (Nat.le_succ p)]
    abel
  · exact (h.proj _).isSelfAdjoint.sub (h.proj _).isSelfAdjoint

lemma piece_orth {p q : ℕ} (hp : p ≠ q) :
    (X (p+1) - X p) * (X (q+1) - X q) = 0 := by
  rw [sub_mul,mul_sub,mul_sub]
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · rw [h.nested (show p+1 ≤ q+1 by omega),h.nested (show p+1 ≤ q by omega),
      h.nested (show p ≤ q+1 by omega),h.nested hlt.le]
    abel
  · rw [h.absorb (show q+1 ≤ p+1 by omega),h.absorb (show q ≤ p+1 by omega),
      h.absorb (show q+1 ≤ p by omega),h.absorb hgt.le]
    abel

def pieces : Partition (CMatrix d) D where
  P p := X (p.val+1) - X p.val
  proj p := h.piece_proj p.val
  orth p q hpq := h.piece_orth (fun he => hpq (Fin.ext he))
  total := by
    rw [Fin.sum_univ_eq_sum_range (fun k => X (k+1) - X k),Finset.sum_range_sub,
      h.top,h.zero,sub_zero]

lemma uniform : Uniform h.pieces := by
  intro p
  have hsub (A B : CMatrix d) : normalizedTrace (A-B) = normalizedTrace A - normalizedTrace B := by
    rw [normalizedTrace,Matrix.trace_sub,sub_div]
    rfl
  change (normalizedTrace (X (p.val+1) - X p.val)).re = _
  rw [hsub,Complex.sub_re,h.rank _ p.isLt,h.rank _ (le_of_lt p.isLt)]
  push_cast
  ring

lemma diag {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (E : Partition A (D+1)) :
    h.pieces.diag (E.tail τ) = ∑ a, (τ (E.P a)).re • X a.val :=
  flag_summation X h.zero (fun a => (τ (E.P a)).re)

end Equidistant
end SynchronousBinary.Tsirelson.Weighted.Horn
