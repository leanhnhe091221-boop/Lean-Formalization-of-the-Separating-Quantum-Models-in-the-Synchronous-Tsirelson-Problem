import SynchronousBinary.Eight.Words.IntervalWordProductLimit
import SynchronousBinary.Eight.Words.IntervalWordCommonSupport
import SynchronousBinary.Eight.Kernels.ClippedWeightKernel

/-! Convergence of the paper's actual rational kernel averages and interval
normalizations. The auxiliary clamping disappears on the common support. -/
namespace SynchronousBinary.IntervalWord
open Filter PeriodicKernel
open scoped Topology BigOperators

theorem empirical_kernel_tendsto {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 3≤l) (hp : ∀ j l, l∈S → 0≤p j l)
    (hsum : ∀ j, ∑ l∈S, p j l=1) (i j : Fin m) :
    Tendsto (fun R : ℕ => kernelForm (empiricalFunctional S p R i) (empiricalFunctional S p R j))
      atTop (𝓝 (kernelForm (periodMixture S (p i)) (periodMixture S (p j)))) := by
  let c : ℝ := 1/(2:ℝ)^(7+S.sup id)
  have hc : 0<c := by dsimp [c]; positivity
  have hc1 : c≤1 := by
    dsimp [c]
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hS2 : ∀ l∈S, 2≤l := fun l hl => le_trans (by norm_num) (hS l hl)
  have ht := empirical_product_tendsto S p hS hp hsum i j (clippedWeightKernel c)
    (1/c) (2/c^2) (by positivity) (by positivity)
    (fun x hx y hy => clippedWeightKernel_bound c hc hc1 x y hx hy)
    (fun x hx z hz y hy => clippedWeightKernel_lipschitz_left c hc hc1 x z y hx hz hy)
    (fun x hx y hy z hz => clippedWeightKernel_lipschitz_right c hc hc1 x y z hx hy hz)
  have hactual (R : ℕ) :
      empiricalFunctional S p R i (fun x => empiricalFunctional S p R j (clippedWeightKernel c x))=
      kernelForm (empiricalFunctional S p R i) (empiricalFunctional S p R j) := by
    simp only [kernelForm,LinearMap.mk₂_apply]
    apply empirical_congr_support S p hS2 R i
    intro x hx
    apply empirical_congr_support S p hS2 R j
    intro y hy
    exact congrArg₂ (weightKernel 256) (max_eq_right hx.1) (max_eq_right hy.1)
  have htarget : periodMixture S (p i) (fun x => periodMixture S (p j) (clippedWeightKernel c x))=
      kernelForm (periodMixture S (p i)) (periodMixture S (p j)) := by
    simp only [kernelForm,LinearMap.mk₂_apply]
    apply periodMixture_congr_support S (p i) hS
    intro x hx
    apply periodMixture_congr_support S (p j) hS
    intro y hy
    exact congrArg₂ (weightKernel 256) (max_eq_right hx.1) (max_eq_right hy.1)
  simpa only [hactual,htarget] using ht

theorem empirical_normalization_tendsto {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 3≤l) (hp : ∀ j l, l∈S → 0≤p j l)
    (hsum : ∀ j, ∑ l∈S, p j l=1) (j : Fin m) :
    Tendsto (fun R : ℕ => empiricalFunctional S p R j (fun x => 1+rho x)) atTop
      (𝓝 (periodMixture S (p j) (fun x => 1+rho x))) := by
  have hf : ContinuousOn (fun x : ℝ => 1+rho x) (Set.Icc 0 1) := by
    apply continuousOn_const.add
    unfold rho
    exact (continuousOn_const.sub continuousOn_id).div (continuousOn_const.add continuousOn_id)
      (fun x hx => by linarith [hx.1])
  simpa only [empiricalFunctional_apply,periodMixture_apply] using empirical_tendsto S p hS hp hsum j _ hf

theorem empirical_normalization_lower {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ) (j : Fin m) :
    1≤empiricalFunctional S p R j (fun x => 1+rho x) := by
  have hm : 0<m := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hρ : 0≤empiricalFunctional S p R j rho := by
    change 0≤empirical S p R j rho
    unfold empirical
    apply div_nonneg ?_ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro i _
    obtain ⟨hlo,hhi⟩ := normalizedRead_bounds hm S p hS R (start S p R j+i)
    exact (rho_bounds _ hlo hhi).1
  change 1≤empiricalFunctional S p R j ((fun _ => 1)+rho)
  rw [map_add,empirical_one]
  linarith

end SynchronousBinary.IntervalWord
