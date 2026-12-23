import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace SynchronousBinary.HyperfiniteConstruction
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem cyclic_linear_matrix_trace (φ : Matrix I I ℂ →ₗ[ℂ] ℂ)
    (hφ : ∀ a b, φ (a*b)=φ (b*a)) (a : Matrix I I ℂ) :
    φ a=φ 1*(Matrix.trace a/Fintype.card I) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  let c := φ (Matrix.single i₀ i₀ 1)
  have hdiag (i : I) : φ (Matrix.single i i 1)=c := by
    have h := hφ (Matrix.single i i₀ 1) (Matrix.single i₀ i 1)
    simpa only [Matrix.single_mul_single_same,mul_one,c] using h
  have hoff (i j : I) (hij : i ≠ j) : φ (Matrix.single i j 1)=0 := by
    have h := hφ (Matrix.single i i 1) (Matrix.single i j 1)
    simpa [Matrix.single_mul_single_of_ne,hij,Ne.symm hij] using h
  have hs (i j : I) (z : ℂ) : Matrix.single i j z=z • Matrix.single i j (1 : ℂ) := by
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
  have he (i j : I) (z : ℂ) : φ (Matrix.single i j z)=if i=j then z*c else 0 := by
    rw [hs,map_smul,smul_eq_mul]
    by_cases hij : i=j
    · subst j; simp only [hdiag,ite_true]
    · simp only [hoff i j hij,mul_zero,if_neg hij]
  have hall (b : Matrix I I ℂ) : φ b=Matrix.trace b*c := by
    calc
      φ b=φ (∑ i,∑ j,Matrix.single i j (b i j)) := congrArg φ (Matrix.matrix_eq_sum_single b)
      _=Matrix.trace b*c := by simp [he,Matrix.trace,Matrix.diag,Finset.sum_mul]
  have hone : φ 1=(Fintype.card I : ℂ)*c := by simpa using hall 1
  rw [hall a,hone]
  have hc : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

end SynchronousBinary.HyperfiniteConstruction
