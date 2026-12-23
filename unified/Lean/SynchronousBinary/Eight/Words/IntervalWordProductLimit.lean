import SynchronousBinary.Eight.Words.IntervalWordUniformTests

/-! Product convergence follows from the proved uniform estimates and the
norm bound for actual finite probability averages. -/
namespace SynchronousBinary.IntervalWord
open Filter PeriodicKernel
open scoped Topology BigOperators

theorem empirical_product_tendsto {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 3≤l) (hp : ∀ j l, l∈S → 0≤p j l)
    (hsum : ∀ j, ∑ l∈S, p j l=1) (i j : Fin m) (F : ℝ → ℝ → ℝ)
    (C L : ℝ) (hC : 0≤C) (hL : 0≤L)
    (hFC : ∀ x∈Set.Icc (0:ℝ) 1, ∀ y∈Set.Icc (0:ℝ) 1, |F x y|≤C)
    (hFx : ∀ x∈Set.Icc (0:ℝ) 1, ∀ z∈Set.Icc (0:ℝ) 1, ∀ y∈Set.Icc (0:ℝ) 1,
      |F x y-F z y|≤L*|x-z|)
    (hFy : ∀ x∈Set.Icc (0:ℝ) 1, ∀ y∈Set.Icc (0:ℝ) 1, ∀ z∈Set.Icc (0:ℝ) 1,
      |F x y-F x z|≤L*|y-z|) :
    Tendsto (fun R : ℕ => empiricalFunctional S p R i (fun x => empiricalFunctional S p R j (F x)))
      atTop (𝓝 (periodMixture S (p i) (fun x => periodMixture S (p j) (F x)))) := by
  obtain ⟨E,hE,he⟩ := exists_uniform_test_error S p hS hp hsum i C L hC hL
  obtain ⟨D,hD,hd⟩ := exists_uniform_test_error S p hS hp hsum j C L hC hL
  let g := fun x => periodMixture S (p j) (F x)
  have hgC : ∀ x∈Set.Icc (0:ℝ) 1, |g x|≤C := fun x hx =>
    periodMixture_abs_bound S (p j) hS (hp j) (hsum j) (F x) C (hFC x hx)
  have hgL : ∀ x∈Set.Icc (0:ℝ) 1, ∀ z∈Set.Icc (0:ℝ) 1, |g x-g z|≤L*|x-z| := by
    intro x hx z hz
    change |periodMixture S (p j) (F x)-periodMixture S (p j) (F z)|≤_
    rw [← map_sub]
    exact periodMixture_abs_bound S (p j) hS (hp j) (hsum j) _ _ (hFx x hx z hz)
  have hb (R : ℕ) :
      |empiricalFunctional S p R i (fun x => empiricalFunctional S p R j (F x))-
        periodMixture S (p i) g|≤D R+E R := by
    have hfirst : |empiricalFunctional S p R i (fun x => empiricalFunctional S p R j (F x))-
        empiricalFunctional S p R i g|≤D R := by
      rw [← map_sub]
      apply empirical_abs_bound S p (fun l hl => le_trans (by norm_num) (hS l hl)) R i
      intro x hx
      exact hd R (F x) (hFC x hx) (hFy x hx)
    exact (abs_sub_le _ (empiricalFunctional S p R i g) _).trans (add_le_add hfirst (he R g hgC hgL))
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) hb (by simpa using hD.add hE)

end SynchronousBinary.IntervalWord
