import SynchronousBinary.Eight.Words.IntervalWordLength
import SynchronousBinary.Eight.Compression.BinaryFractionRepetition
import SynchronousBinary.Eight.Kernels.PeriodicKernelAtoms
import Mathlib.Data.List.Rotate
import Mathlib.Algebra.Group.Fin.Basic

/-! The paper's periodic atoms are the actual normalized cyclic readings of
10^(l-1), rather than an independently stipulated distribution. -/
namespace SynchronousBinary
open scoped BigOperators
open BinaryWord IntervalWord

lemma numeral_replicate_false (n : ℕ) : numeral (List.replicate n false)=0 := by
  induction n with
  | zero => simp [numeral]
  | succ n ih => simp [List.replicate_succ,numeral_cons,ih]

lemma numeral_one_hot (a b : ℕ) :
    numeral (List.replicate a false++true::List.replicate b false)=2^b := by
  simp [numeral_append_words,numeral_cons,numeral_replicate_false]

theorem one_hot_normalized_fraction (a b : ℕ) :
    periodicFraction (List.replicate a false++true::List.replicate b false)/(23/28)=
      PeriodicKernel.atom (a+b+1) (a+1) := by
  have hd : (2:ℝ)^(a+b+1)-1≠0 := by
    have hh := one_lt_pow₀ (by norm_num : (1:ℝ)<2) (by omega : a+b+1≠0)
    linarith
  have hp : (2:ℝ)^(a+b+1)=(2:ℝ)^(a+1)*(2:ℝ)^b := by
    rw [show a+b+1=(a+1)+b by omega,pow_add]
  have hd' : 1-1/(2:ℝ)^(a+b+1)≠0 := by
    intro he
    have hpow : (2:ℝ)^(a+b+1)≠0 := by positivity
    have hh := (div_eq_one_iff_eq hpow).mp (show 1/(2:ℝ)^(a+b+1)=1 by linarith)
    apply hd
    linarith
  simp only [periodicFraction,numeral_one_hot,List.length_append,List.length_cons,
    List.length_replicate,Nat.cast_pow,Nat.cast_ofNat,PeriodicKernel.atom,PeriodicKernel.u,
    div_pow,one_pow]
  rw [show a+(b+1)=a+b+1 by omega]
  field_simp
  rw [hp]
  ring

lemma period_neg_rotate (l : ℕ) (hl : 0<l) (j : Fin l) :
    (period l).rotate (-j).val=List.replicate j.val false++true::List.replicate (l-j.val-1) false := by
  let : NeZero l := ⟨hl.ne'⟩
  by_cases hj : j=0
  · subst j
    simp [period]
  · have hj0 : 0<j.val := by
      by_contra h
      apply hj
      exact Fin.ext (by simpa using (show j.val=0 by omega))
    rw [Fin.val_neg,if_neg hj,List.rotate_eq_drop_append_take (by rw [period_length l hl]; omega)]
    have he : l-j.val=(l-j.val-1)+1 := by omega
    rw [period,he]
    simp only [List.drop_succ_cons,List.drop_replicate,List.take_succ_cons,List.take_replicate]
    rw [show l-1-(l-j.val-1)=j.val by omega,
      Nat.min_eq_left (by omega : l-j.val-1≤l-1)]
    simp

theorem periodic_word_atom (l : ℕ) (hl : 0<l) (j : Fin l) :
    periodicFraction ((period l).rotate (-j).val)/(23/28)=PeriodicKernel.atom l (j.val+1) := by
  rw [period_neg_rotate l hl j]
  have he : j.val+(l-j.val-1)+1=l := by omega
  simpa only [he] using one_hot_normalized_fraction j.val (l-j.val-1)

theorem sigma_cyclic_readings (l : ℕ) (hl : 0<l) (f : ℝ → ℝ) :
    (1/(l:ℝ))*(∑ j : Fin l, f (periodicFraction ((period l).rotate j.val)/(23/28)))=
      PeriodicKernel.sigma l f := by
  let : NeZero l := ⟨hl.ne'⟩
  rw [PeriodicKernel.sigma_apply]
  congr 1
  calc
    _ = ∑ j : Fin l, f (periodicFraction ((period l).rotate (-j).val)/(23/28)) :=
      (Equiv.sum_comp (Equiv.neg (Fin l)) _).symm
    _ = ∑ j : Fin l, f (PeriodicKernel.atom l (j.val+1)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [periodic_word_atom l hl j]
    _ = _ := Fin.sum_univ_eq_sum_range (fun j : ℕ => f (PeriodicKernel.atom l (j+1))) l

end SynchronousBinary
