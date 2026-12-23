import SynchronousBinary.Eight.Words.IntervalWordMeasureBounds

/-! The actual readings and all atoms of the prescribed periodic mixtures
lie in the same compact subinterval of (0,1]. -/
namespace SynchronousBinary.IntervalWord
open BinaryWord PeriodicKernel
open scoped BigOperators

theorem normalizedRead_lower {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R i : ℕ) : 1/(2:ℝ)^(7+S.sup id)≤normalizedRead S p R i := by
  have hk : 0<(word m S p R).length :=
    lt_of_le_of_lt (Nat.zero_le _) (start_lt S p R ⟨0,hm⟩)
  have hh := (word_uniform_positive_support m hm S p hS).2 R
    ⟨i%(word m S p R).length,Nat.mod_lt _ hk⟩
  simp only [List.rotate_mod] at hh
  exact hh.1

theorem period_atom_lower (S : Finset ℕ) (l : ℕ) (hlS : l∈S) (hl : 3≤l)
    (j : ℕ) (hj : j≤l) : 1/(2:ℝ)^(7+S.sup id)≤atom l j := by
  have hhalf := half_pow_bounds l hl
  have hd : 0<1-(1/2:ℝ)^l := by linarith
  have hu : 1≤u/(1-(1/2:ℝ)^l) := by
    apply (le_div_iff₀ hd).mpr
    norm_num [u]
    linarith [hhalf.1]
  have hsup : l≤S.sup id := Finset.le_sup (f:=id) hlS
  have hj' : j≤7+S.sup id := by omega
  calc
    _ = (1/2:ℝ)^(7+S.sup id) := by rw [div_pow,one_pow]
    _ ≤ (1/2:ℝ)^j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj'
    _ ≤ atom l j := by unfold atom; exact le_mul_of_one_le_left (by positivity) hu

theorem empirical_congr_support {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ) (j : Fin m) (f g : ℝ → ℝ)
    (hfg : ∀ x∈Set.Icc (1/(2:ℝ)^(7+S.sup id)) 1, f x=g x) :
    empiricalFunctional S p R j f=empiricalFunctional S p R j g := by
  have hm : 0<m := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  change empirical S p R j f=empirical S p R j g
  unfold empirical
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact hfg _ ⟨normalizedRead_lower hm S p hS R _,(normalizedRead_bounds hm S p hS R _).2⟩

theorem periodMixture_congr_support (S : Finset ℕ) (p : ℕ → ℝ)
    (hS : ∀ l∈S, 3≤l) (f g : ℝ → ℝ)
    (hfg : ∀ x∈Set.Icc (1/(2:ℝ)^(7+S.sup id)) 1, f x=g x) :
    periodMixture S p f=periodMixture S p g := by
  simp only [periodMixture_apply,sigma_apply]
  apply Finset.sum_congr rfl
  intro l hl
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  have hjl : j+1≤l := by have := Finset.mem_range.mp hj; omega
  exact hfg _ ⟨period_atom_lower S l hl (hS l hl) (j+1) hjl,
    (atom_bounds l (j+1) (hS l hl) (by omega)).2⟩

end SynchronousBinary.IntervalWord
