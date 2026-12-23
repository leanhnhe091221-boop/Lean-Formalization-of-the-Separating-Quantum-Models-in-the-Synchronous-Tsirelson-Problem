import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.NoncommRing

/-! The unitary-variation step in the four-projection argument. -/
noncomputable section
namespace SynchronousBinary
namespace FourStationarity
open NormedSpace

variable {A : Type*} [CStarAlgebra A]

set_option backward.isDefEq.respectTransparency false in
/-- Differentiation of the actual exponential conjugation path. -/
theorem conjugation_derivative (τ : A →L[ℝ] ℝ) (P K X : A) :
    HasDerivAt (fun t : ℝ => τ (exp (t • X) * P * exp (t • (-X)) * K))
      (τ ((X*P-P*X)*K)) 0 := by
  have hp : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const X (0 : ℝ)
  have hn : HasDerivAt (fun t : ℝ => exp (t • (-X))) (-X) 0 := by
    simpa using hasDerivAt_exp_smul_const (-X) (0 : ℝ)
  have h := τ.hasFDerivAt.comp_hasDerivAt 0 (((hp.mul_const P).mul hn).mul_const K)
  simpa [sub_eq_add_neg, Function.comp_def] using h

/-- At a global maximum under unitary conjugation, a self-adjoint element
commutes with the self-adjoint coefficient of the objective. Faithfulness
is stated in its usual square-zero form for the real part of the trace. -/
theorem commute_of_unitary_maximum (τ : A →L[ℝ] ℝ)
    (htr : ∀ a b : A, τ (a*b) = τ (b*a))
    (hfaith : ∀ a : A, τ (star a*a)=0 → a=0)
    (P K : A) (hP : IsSelfAdjoint P) (hK : IsSelfAdjoint K)
    (hmax : ∀ u : unitary A, τ ((u : A)*P*star (u : A)*K) ≤ τ (P*K)) :
    Commute P K := by
  let X := P*K-K*P
  have hx : star X = -X := by
    simp only [X, star_sub, star_mul, hP.star_eq, hK.star_eq, neg_sub]
  have hp (t : ℝ) : exp (t • X) ∈ unitary A := by
    let : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    apply exp_mem_unitary_of_mem_skewAdjoint
    change star (t • X) = -(t • X)
    simp only [star_smul, star_trivial, hx, smul_neg]
  have hm (t : ℝ) : τ (exp (t • X)*P*exp (t • (-X))*K) ≤ τ (P*K) := by
    have h := hmax ⟨exp (t • X), hp t⟩
    simpa only [star_exp, star_smul, star_trivial, hx, smul_neg] using h
  have hl : IsLocalMax (fun t : ℝ => τ (exp (t • X)*P*exp (t • (-X))*K)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa using hm t
  have hd := hl.hasDerivAt_eq_zero (conjugation_derivative τ P K X)
  have he : τ ((X*P-P*X)*K) = τ (X*X) := by
    rw [sub_mul, map_sub, mul_assoc X P K, mul_assoc P X K,
      htr P (X*K), ← map_sub]
    congr 1
    dsimp [X]
    noncomm_ring
  rw [he] at hd
  have hz : X = 0 := hfaith X (by simp only [hx, neg_mul, map_neg, hd, neg_zero])
  exact sub_eq_zero.mp hz

end FourStationarity
end SynchronousBinary
