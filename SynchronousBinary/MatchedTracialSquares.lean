import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SynchronousBinary
variable {I A B : Type*} [Fintype I] [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]

theorem matched_quadratic_traces (τ : A →ₗ[ℂ] ℂ) (σ : B →ₗ[ℂ] ℂ)
    (P : I → A) (Q : I → B) (h : ∀ i j, τ (P i*P j)=σ (Q i*Q j)) (c : I → ℂ) :
    τ ((∑ i, c i • P i)*(∑ i, c i • P i))=
      σ ((∑ i, c i • Q i)*(∑ i, c i • Q i)) := by
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,h]

end SynchronousBinary
