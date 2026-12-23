import SynchronousBinary.Eight.Kernels.KernelBlockLimits
import SynchronousBinary.Eight.Compression.GramPerturbation

noncomputable section
namespace SynchronousBinary.PeriodicKernel
open Filter
open scoped Topology BigOperators

def blockCombination (p : ℕ) (s : ℝ) (N L : ℕ) : (Fin p → ℝ) →ₗ[ℝ] AtomicFunctional where
  toFun c := ∑ i, c i • blockVector s N L i
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c d := by simp [mul_smul, Finset.smul_sum]

theorem blockCombination_form (p : ℕ) (s : ℝ) (N L : ℕ) (c : Fin p → ℝ) :
    s*kernelForm (blockCombination p s N L c) (blockCombination p s N L c)=
      ∑ i, ∑ j, c i*c j*(s*kernelForm (blockVector s N L i) (blockVector s N L j)) := by
  change s*kernelForm (∑ i, c i • blockVector s N L i) (∑ i, c i • blockVector s N L i)=_
  simp only [map_sum, LinearMap.sum_apply, LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem exists_definite_blocks (p : ℕ) (hp : 0<p) (s : ℝ) (hs : s=1 ∨ s= -1) :
    ∃ N L : ℕ, 4≤N ∧ 8<L ∧ ∀ c : Fin p → ℝ, c≠0 →
      0<s*kernelForm (blockCombination p s N L c) (blockCombination p s N L c) := by
  let α := 2*(dyadicKernelLimit 8+s*dyadicKernelLimit 0)
  have hα : 0<α := by
    rcases hs with rfl | rfl <;> dsimp [α] <;>
      linarith [dyadic_kernel_gap.1, dyadic_kernel_gap.2]
  have hpr : 0<(p:ℝ) := by exact_mod_cast hp
  let δ := α/(4*p)
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨L, hL, hlim⟩ := blockLimit_approximation s hs δ hδ
  have he (i j : Fin p) : ∀ᶠ N : ℕ in atTop,
      |s*kernelForm (blockVector s N L i) (blockVector s N L j)-blockLimit s L i j|≤δ := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (block_pairing_limit s L i j) δ hδ
    filter_upwards [eventually_ge_atTop N₀] with N hN
    simpa only [Real.dist_eq] using (hN₀ N hN).le
  have hall : ∀ᶠ N : ℕ in atTop, ∀ i j : Fin p,
      |s*kernelForm (blockVector s N L i) (blockVector s N L j)-blockLimit s L i j|≤δ := by
    simpa only [eventually_all] using he
  obtain ⟨N, hclose, hN⟩ := (hall.and (eventually_ge_atTop 4)).exists
  refine ⟨N, L, hN, hL, ?_⟩
  intro c hc
  rw [blockCombination_form]
  apply gram_perturbation_positive hp _ α hα _ c hc
  intro i j
  have hi : |blockLimit s L i j-(if i=j then α else 0)|≤δ := by
    simpa only [Fin.val_inj] using hlim i j
  calc
    _ ≤ |s*kernelForm (blockVector s N L i) (blockVector s N L j)-blockLimit s L i j|+
        |blockLimit s L i j-(if i=j then α else 0)| := abs_sub_le _ _ _
    _ ≤ δ+δ := add_le_add (hclose i j) hi
    _ = α/(2*p) := by dsimp [δ]; ring

end SynchronousBinary.PeriodicKernel
