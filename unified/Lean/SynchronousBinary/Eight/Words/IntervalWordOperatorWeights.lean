import SynchronousBinary.Eight.Words.IntervalWordCoordinates
import SynchronousBinary.Eight.Words.IntervalWordWeightDefinitions
import SynchronousBinary.Eight.Words.IntervalWordKernelLimit
import SynchronousBinary.Eight.Clocks.ClockPartitionDefinitions

/-! The operator partition masses and weights agree exactly with the actual
interval normalizations and double averages used in Proposition word. -/
namespace SynchronousBinary.IntervalWord
open PeriodicKernel
open scoped BigOperators

theorem position_fiber_average {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (R : ℕ) (j : Fin m) (f : ℝ → ℝ) :
    (∑ i with positionLabel S p R i=j, f (positionLevel S p R i))=
      ((interval S (p j) R (j.val == 0)).length:ℝ)*empirical S p R j f := by
  rw [position_fiber_sum]
  simp only [positionLevel]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (normalizedRead S p R (start S p R j+i)))
    (interval S (p j) R (j.val == 0)).length]
  have hn : ((interval S (p j) R (j.val == 0)).length:ℝ)≠0 := by
    exact_mod_cast (interval_length_pos S (p j) R (j.val == 0)).ne'
  unfold empirical
  field_simp

theorem position_mass {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) (j : Fin m) :
    ClockPartition.mass (positionLabel S p R) (positionLevel S p R) j=
      ((interval S (p j) R (j.val == 0)).length:ℝ)*intervalNormalization S p R j := by
  simpa only [ClockPartition.mass,intervalNormalization,empiricalFunctional_apply] using
    position_fiber_average S p R j (fun x => 1+rho x)

theorem position_double_average {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (R : ℕ) (j l : Fin m) (F : ℝ → ℝ → ℝ) :
    (∑ i with positionLabel S p R i=j, ∑ k with positionLabel S p R k=l,
      F (positionLevel S p R i) (positionLevel S p R k))=
      ((interval S (p j) R (j.val == 0)).length:ℝ)*
        ((interval S (p l) R (l.val == 0)).length:ℝ)*
        empiricalFunctional S p R j (fun x => empiricalFunctional S p R l (F x)) := by
  simp_rw [position_fiber_average S p R l]
  rw [← Finset.mul_sum,position_fiber_average S p R j (fun x => empirical S p R l (F x))]
  simp only [empiricalFunctional_apply]
  ring

theorem position_weight {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) (j l : Fin m) :
    ClockPartition.weight (positionLabel S p R) (positionLevel S p R) 256 j l=
      intervalWeight S p R j l := by
  have hj : ((interval S (p j) R (j.val == 0)).length:ℝ)≠0 := by
    exact_mod_cast (interval_length_pos S (p j) R (j.val == 0)).ne'
  have hl : ((interval S (p l) R (l.val == 0)).length:ℝ)≠0 := by
    exact_mod_cast (interval_length_pos S (p l) R (l.val == 0)).ne'
  rw [ClockPartition.weight,position_double_average,position_mass,position_mass]
  simp only [intervalWeight,kernelForm,LinearMap.mk₂_apply]
  field_simp

theorem position_weight_error {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (Q : Fin m → Fin m → ℝ) (c₀ α : ℝ) (R : ℕ) (j l : Fin m) :
    |ClockPartition.weight (positionLabel S p R) (positionLevel S p R) 256 j l-(c₀+α*Q j l)|≤
      maxWeightError hm S p Q c₀ α R := by
  rw [position_weight]
  exact Finset.le_sup' (fun ij : Fin m × Fin m =>
    |intervalWeight S p R ij.1 ij.2-(c₀+α*Q ij.1 ij.2)|) (Finset.mem_univ (j,l))

theorem actual_partition_weights {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) :
    ∃ e : Position S p R ≃ Fin (word m S p R).length,
      (∀ i, (e i).val=start S p R i.1+i.2.val) ∧
      (∀ j, ClockPartition.mass (positionLabel S p R) (positionLevel S p R) j=
        ((interval S (p j) R (j.val == 0)).length:ℝ)*intervalNormalization S p R j) ∧
      (∀ j l, ClockPartition.weight (positionLabel S p R) (positionLevel S p R) 256 j l=
        intervalWeight S p R j l) :=
  ⟨positionEquiv S p R,positionEquiv_index S p R,position_mass S p R,position_weight S p R⟩

end SynchronousBinary.IntervalWord
