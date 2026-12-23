import SynchronousBinary.Eight.Words.IntervalWordBodyTests

/-! The complete interval estimate includes its marker and distinguishing
suffix, so it applies to the actual empirical averages. -/
namespace SynchronousBinary.IntervalWord
open BinaryWord
open scoped BigOperators

lemma word_split_interval {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) (j : Fin m) :
    ∃ a b : List Bool, word m S p R=a++(interval S (p j) R (j.val == 0)++b) ∧
      a.length=start S p R j := by
  let ls := List.ofFn (fun i : Fin m => interval S (p i) R (i.val == 0))
  have hj : j.val<ls.length := by simp [ls]
  refine ⟨(ls.take j.val).flatten,(ls.drop (j.val+1)).flatten,?_,rfl⟩
  simpa [ls,word] using flatten_split_at ls ⟨j.val,hj⟩

theorem interval_test_sum_error {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 3≤l) (R : ℕ) (j : Fin m) (f : ℝ → ℝ) (ε L C : ℝ)
    (hε : 0≤ε) (hL : 0≤L) (hC : 0≤C) (hfC : ∀ x∈Set.Icc (0:ℝ) 1, |f x|≤C)
    (hf : ∀ x∈Set.Icc (0:ℝ) 1, ∀ y∈Set.Icc (0:ℝ) 1, |f x-f y|≤ε+L*|x-y|) :
    |(∑ i∈Finset.range (interval S (p j) R (j.val == 0)).length,
        f (normalizedRead S p R (start S p R j+i)))-
      ∑ l∈S, ((repetitions (p j l) l R*l:ℕ):ℝ)*PeriodicKernel.sigma l f|≤
      C*(3*(R:ℝ)+7)+((interval S (p j) R (j.val == 0)).length:ℝ)*ε+
      L*(2*(S.card:ℝ)+2*((interval S (p j) R (j.val == 0)).length:ℝ)/(2:ℝ)^(3+3*R)) := by
  obtain ⟨a,b,hw,ha⟩ := word_split_interval S p R j
  let v := markerPrefix R++suffix (j.val == 0)
  let t := body S (p j) R
  have hv : (interval S (p j) R (j.val == 0)).length=v.length+t.length := by
    simp only [interval,List.length_append,v,t]
  have hvle : (v.length:ℝ)≤3*(R:ℝ)+7 := by
    have hh := (suffix_length_bounds (j.val == 0)).2
    have hn : v.length≤3*R+7 := by simp only [v,List.length_append,prefix_length]; omega
    exact_mod_cast hn
  have htlen : (t.length:ℝ)≤(interval S (p j) R (j.val == 0)).length := by
    rw [hv,Nat.cast_add]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have he : word m S p R=(a++v)++(t++b) := by
    simpa only [v,t,interval,List.append_assoc] using hw
  have hb := period_blocks_test_error hm S p (fun l hl => by have := hS l hl; omega) R
    (fun l => repetitions (p j l) l R) (S.sort (·≤·))
    (fun l hl => hS l (by simpa using hl)) (a++v) b he f ε L hL hf
  have hsort : ((S.sort (·≤·)).map fun l =>
      ((repetitions (p j l) l R*l:ℕ):ℝ)*PeriodicKernel.sigma l f).sum=
      ∑ l∈S, ((repetitions (p j l) l R*l:ℕ):ℝ)*PeriodicKernel.sigma l f := by
    rw [← Multiset.sum_coe,← Multiset.map_coe,Finset.sort_eq]
    rfl
  rw [hsort,Finset.length_sort] at hb
  change |(∑ i∈Finset.range t.length, f (normalizedRead S p R ((a++v).length+i)))-
      ∑ l∈S, ((repetitions (p j l) l R*l:ℕ):ℝ)*PeriodicKernel.sigma l f|≤
    (t.length:ℝ)*ε+L*(2*(S.card:ℝ)+2*(t.length:ℝ)/(2:ℝ)^(3+3*R)) at hb
  have hpref : |∑ i∈Finset.range v.length, f (normalizedRead S p R (start S p R j+i))|≤C*(v.length:ℝ) := by
    calc
      _ ≤ ∑ i∈Finset.range v.length, |f (normalizedRead S p R (start S p R j+i))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i∈Finset.range v.length, C := Finset.sum_le_sum (fun i _ =>
        hfC _ (normalizedRead_bounds hm S p (fun l hl => by have := hS l hl; omega) R _))
      _ = _ := by simp [mul_comm]
  rw [hv,Finset.sum_range_add]
  have hshift : (∑ i∈Finset.range t.length, f (normalizedRead S p R (start S p R j+(v.length+i))))=
      ∑ i∈Finset.range t.length, f (normalizedRead S p R ((a++v).length+i)) := by
    simp only [List.length_append,ha,Nat.add_assoc]
  rw [hshift,add_sub_assoc]
  apply (abs_add_le _ _).trans
  have hden : 0≤(2:ℝ)^(3+3*R) := by positivity
  have hbody := mul_le_mul_of_nonneg_left
    (add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htlen (by norm_num : (0:ℝ)≤2)) hden)
      (2*(S.card:ℝ))) hL
  have hp := mul_le_mul_of_nonneg_left hvle hC
  have ht := mul_le_mul_of_nonneg_right htlen hε
  rw [hv] at hbody ht
  linarith

theorem empirical_test_error {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 3≤l) (R : ℕ) (j : Fin m) (f : ℝ → ℝ) (ε L C : ℝ)
    (hε : 0≤ε) (hL : 0≤L) (hC : 0≤C) (hfC : ∀ x∈Set.Icc (0:ℝ) 1, |f x|≤C)
    (hf : ∀ x∈Set.Icc (0:ℝ) 1, ∀ y∈Set.Icc (0:ℝ) 1, |f x-f y|≤ε+L*|x-y|) :
    |empirical S p R j f-
      ∑ l∈S, (((repetitions (p j l) l R:ℝ)*l)/(interval S (p j) R (j.val == 0)).length)*PeriodicKernel.sigma l f|≤
      C*((3*(R:ℝ)+7)/(interval S (p j) R (j.val == 0)).length)+ε+
      L*(2*(S.card:ℝ)/(interval S (p j) R (j.val == 0)).length+2/(2:ℝ)^(3+3*R)) := by
  let N : ℝ := (interval S (p j) R (j.val == 0)).length
  have hN : 0<N := by
    dsimp [N]
    exact_mod_cast interval_length_pos S (p j) R (j.val == 0)
  have he := div_le_div_of_nonneg_right (interval_test_sum_error hm S p hS R j f ε L C hε hL hC hfC hf) hN.le
  have hsum : (∑ l∈S, ((repetitions (p j l) l R*l:ℕ):ℝ)*PeriodicKernel.sigma l f)/N=
      ∑ l∈S, (((repetitions (p j l) l R:ℝ)*l)/N)*PeriodicKernel.sigma l f := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    push_cast
    ring
  have habs (x : ℝ) : |x|/N=|x/N| := by rw [abs_div,abs_of_pos hN]
  rw [habs,sub_div,hsum] at he
  change |empirical S p R j f-_|≤_ at he
  refine he.trans_eq ?_
  change (C*(3*(R:ℝ)+7)+N*ε+L*(2*(S.card:ℝ)+2*N/(2:ℝ)^(3+3*R)))/N=
    C*((3*(R:ℝ)+7)/N)+ε+L*(2*(S.card:ℝ)/N+2/(2:ℝ)^(3+3*R))
  field_simp

end SynchronousBinary.IntervalWord
