import SynchronousBinary.Eight.Words.PeriodicWordAtoms
import SynchronousBinary.Eight.Compression.BinaryFractionBlocks

/-! Every complete repeated period contributes exactly its length times the
paper's atomic average, including the empty repeated block. -/
namespace SynchronousBinary
open scoped BigOperators
open BinaryWord IntervalWord

lemma rotation_add_periods (w : List Bool) (n i : ℕ) :
    w.rotate (n*w.length+i)=w.rotate i := by
  rw [Nat.mul_comm n w.length,← List.rotate_rotate,List.rotate_length_mul]

theorem periodic_readings_sum (l : ℕ) (hl : 0<l) (n : ℕ) (f : ℝ → ℝ) :
    (∑ i∈Finset.range (n*l), f (periodicFraction ((period l).rotate i)/(23/28)))=
      ((n*l:ℕ):ℝ)*PeriodicKernel.sigma l f := by
  let g := fun i : ℕ => f (periodicFraction ((period l).rotate i)/(23/28))
  have hsingle : (∑ i∈Finset.range l, g i)=(l:ℝ)*PeriodicKernel.sigma l f := by
    have hs := sigma_cyclic_readings l hl f
    change (1/(l:ℝ))*(∑ i : Fin l, g i.val)=PeriodicKernel.sigma l f at hs
    rw [Fin.sum_univ_eq_sum_range g l] at hs
    have hlr : (l:ℝ)≠0 := by exact_mod_cast hl.ne'
    have he := congrArg (fun x : ℝ => (l:ℝ)*x) hs
    simpa [hlr,mul_assoc] using he
  have hshift (n i : ℕ) : g (n*l+i)=g i := by
    have hh := rotation_add_periods (period l) n i
    rw [period_length l hl] at hh
    simp only [g,hh]
  change (∑ i∈Finset.range (n*l), g i)=((n*l:ℕ):ℝ)*PeriodicKernel.sigma l f
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih]
    simp_rw [hshift]
    rw [hsingle]
    push_cast
    ring

theorem repeated_period_cyclic_sum (l : ℕ) (hl : 0<l) (n : ℕ) (f : ℝ → ℝ) :
    (∑ i∈Finset.range (List.replicate n (period l)).flatten.length,
      f (periodicFraction ((List.replicate n (period l)).flatten.rotate i)/(23/28)))=
      ((n*l:ℕ):ℝ)*PeriodicKernel.sigma l f := by
  by_cases hn : n=0
  · subst n
    simp
  · rw [BinaryWord.repeat_length,period_length l hl]
    simp_rw [periodicFraction_repeated_rotate (period l) (by rwa [period_length l hl]) n
      (Nat.pos_of_ne_zero hn)]
    exact periodic_readings_sum l hl n f

end SynchronousBinary
