import SynchronousBinary.Tsirelson.RigidPermute
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The leading component of a polynomial of degree at most one
becomes a linear form after homogenization with the marked variable. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute
open MvPolynomial

theorem homogeneous_small {P : MvPolynomial (Fin 8) ℚ} (h : P.totalDegree ≤ 1) :
    ∃ c : Fin 8 → ℚ, ∑ i, c i • (X i : MvPolynomial (Fin 8) ℚ) =
      homogeneousComponent P.totalDegree P * X 7 ^ (1 - P.totalDegree) := by
  rw [← Submodule.mem_span_range_iff_exists_fun,← homogeneousSubmodule_one_eq_span_X,
    mem_homogeneousSubmodule]
  have h₁ := (homogeneousComponent_isHomogeneous P.totalDegree P).mul
    (isHomogeneous_X_pow 7 (1 - P.totalDegree))
  rwa [Nat.add_sub_of_le h] at h₁

theorem linear_of_small {P : MvPolynomial (Fin 8) ℚ} (_hP : P ≠ 0) (h : P.totalDegree ≤ 1) :
    ∃ U : Fin 8 → ℝ, ∀ z : Fin 8 → ℝ,
      aeval z (homogeneousComponent P.totalDegree P) * (z 7)^(1-P.totalDegree) =
        ∑ k, U k * z k := by
  obtain ⟨c,hc⟩ := homogeneous_small h
  refine ⟨fun i => c i,fun z => ?_⟩
  have he := congrArg (aeval z) hc.symm
  simpa only [map_mul,map_pow,map_sum,map_smul,aeval_X,Rat.smul_def] using he

end SynchronousBinary.Tsirelson.Permute
