import SynchronousBinary.Eight.Words.IntervalWordTestBounds
import SynchronousBinary.Eight.Words.IntervalWordBlockApproximation

/-! Summed test-function error on a complete repeated period block. -/
namespace SynchronousBinary.IntervalWord
open BinaryWord
open scoped BigOperators

theorem periodic_block_test_error {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ) (a b : List Bool) (l n : ℕ) (hl : 3≤l)
    (hword : word m S p R=a++((List.replicate n (period l)).flatten++b))
    (f : ℝ → ℝ) (ε L : ℝ) (hL : 0≤L)
    (hf : ∀ x∈Set.Icc (0:ℝ) 1, ∀ y∈Set.Icc (0:ℝ) 1, |f x-f y|≤ε+L*|x-y|) :
    |(∑ i∈Finset.range (n*l), f (normalizedRead S p R (a.length+i)))-
      ((n*l:ℕ):ℝ)*PeriodicKernel.sigma l f|≤
      ((n*l:ℕ):ℝ)*ε+L*(2+2*((n*l:ℕ):ℝ)/(2:ℝ)^(3+3*R)) := by
  rw [← periodic_readings_sum l (by omega) n f,← Finset.sum_sub_distrib]
  have hi (i : ℕ) (hi : i∈Finset.range (n*l)) :
      |f (normalizedRead S p R (a.length+i))-
        f (periodicFraction ((period l).rotate i)/(23/28))|≤
      ε+L*(2*(1/(2:ℝ)^(n*l-i)+1/(2:ℝ)^(3+3*R))) := by
    have he := normalized_periodic_block_error m hm S p R a b (period l) n i (n*l-i)
      hword (by simpa [repeat_length,period_length l (by omega)] using Finset.mem_range.mp hi)
      (by simp [period_length l (by omega)])
    exact (hf _ (normalizedRead_bounds hm S p hS R _) _ (periodic_phase_bounds l hl i)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left he hL) ε)
  calc
    _ ≤ ∑ i∈Finset.range (n*l), |f (normalizedRead S p R (a.length+i))-
        f (periodicFraction ((period l).rotate i)/(23/28))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i∈Finset.range (n*l),
        (ε+L*(2*(1/(2:ℝ)^(n*l-i)+1/(2:ℝ)^(3+3*R)))) := Finset.sum_le_sum hi
    _ = ((n*l:ℕ):ℝ)*ε+L*(2*(∑ i∈Finset.range (n*l), 1/(2:ℝ)^(n*l-i))+
        2*((n*l:ℕ):ℝ)/(2:ℝ)^(3+3*R)) := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.mul_sum,
        Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring
    _ ≤ _ := by nlinarith [sum_inverse_pow_tail (n*l)]

end SynchronousBinary.IntervalWord
