import SynchronousBinary.Eight.Words.IntervalWordBlockTests

/-! Concatenating the actual period blocks adds their test-function errors. -/
namespace SynchronousBinary.IntervalWord
open scoped BigOperators

theorem period_blocks_test_error {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ) (n : ℕ → ℕ) (ls : List ℕ)
    (hls : ∀ l∈ls, 3≤l) (a b : List Bool)
    (hword : word m S p R=a++((ls.flatMap fun l => (List.replicate (n l) (period l)).flatten)++b))
    (f : ℝ → ℝ) (ε L : ℝ) (hL : 0≤L)
    (hf : ∀ x∈Set.Icc (0:ℝ) 1, ∀ y∈Set.Icc (0:ℝ) 1, |f x-f y|≤ε+L*|x-y|) :
    |(∑ i∈Finset.range (ls.flatMap fun l => (List.replicate (n l) (period l)).flatten).length,
        f (normalizedRead S p R (a.length+i)))-
      (ls.map fun l => ((n l*l:ℕ):ℝ)*PeriodicKernel.sigma l f).sum|≤
      ((ls.flatMap fun l => (List.replicate (n l) (period l)).flatten).length:ℝ)*ε+
      L*(2*(ls.length:ℝ)+
        2*((ls.flatMap fun l => (List.replicate (n l) (period l)).flatten).length:ℝ)/(2:ℝ)^(3+3*R)) := by
  induction ls generalizing a with
  | nil => simp
  | cons l ls ih =>
    have hl : 3≤l := hls l (by simp)
    let w := (List.replicate (n l) (period l)).flatten
    let tail := ls.flatMap fun k => (List.replicate (n k) (period k)).flatten
    have hw : w.length=n l*l := by simp [w,period_length l (by omega)]
    have he : word m S p R=a++(w++(tail++b)) := by
      simpa only [List.flatMap_cons,List.append_assoc] using hword
    have hb := periodic_block_test_error hm S p hS R a (tail++b) l (n l) hl he f ε L hL hf
    have ht := ih (fun k hk => hls k (by simp [hk])) (a++w)
      (by simpa only [List.append_assoc] using he)
    change |(∑ i∈Finset.range tail.length, f (normalizedRead S p R ((a++w).length+i)))-
      (ls.map fun k => ((n k*k:ℕ):ℝ)*PeriodicKernel.sigma k f).sum|≤
      (tail.length:ℝ)*ε+L*(2*(ls.length:ℝ)+2*(tail.length:ℝ)/(2:ℝ)^(3+3*R)) at ht
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,List.length_cons]
    change |(∑ i∈Finset.range (w.length+tail.length), f (normalizedRead S p R (a.length+i)))-
      (((n l*l:ℕ):ℝ)*PeriodicKernel.sigma l f+
        (ls.map fun k => ((n k*k:ℕ):ℝ)*PeriodicKernel.sigma k f).sum)|≤_
    rw [Finset.sum_range_add]
    have hshift : (∑ i∈Finset.range tail.length, f (normalizedRead S p R (a.length+(w.length+i))))=
        ∑ i∈Finset.range tail.length, f (normalizedRead S p R ((a++w).length+i)) := by
      simp only [List.length_append,Nat.add_assoc]
    rw [hshift,hw]
    have hab := abs_add_le
      ((∑ i∈Finset.range (n l*l), f (normalizedRead S p R (a.length+i)))-
        ((n l*l:ℕ):ℝ)*PeriodicKernel.sigma l f)
      ((∑ i∈Finset.range tail.length, f (normalizedRead S p R ((a++w).length+i)))-
        (ls.map fun k => ((n k*k:ℕ):ℝ)*PeriodicKernel.sigma k f).sum)
    rw [sub_add_sub_comm] at hab
    apply hab.trans
    have hh := add_le_add hb ht
    convert hh using 1; push_cast; ring

end SynchronousBinary.IntervalWord
