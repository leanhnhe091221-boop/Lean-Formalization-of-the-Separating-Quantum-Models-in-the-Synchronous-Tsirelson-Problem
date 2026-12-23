import SynchronousBinary.Eight.Kernels.KernelDefiniteBlocks
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section
namespace SynchronousBinary.PeriodicKernel
open scoped BigOperators

theorem block_vectors_in_finite_orbit_span (p N L : ℕ) (hN : 4≤N) (s : ℝ) :
    ∃ S : Finset ℕ, (∀ l∈S, 3≤l) ∧
      ∀ c : Fin p → ℝ, blockCombination p s N L c∈orbitSpan S := by
  let S := (Finset.range (N+L*p+10)).filter (fun l => 3≤l)
  refine ⟨S, ?_, ?_⟩
  · intro l hl
    exact (Finset.mem_filter.mp hl).2
  have hweighted (k : ℕ) (hk : 4≤k) (hkmax : k<N+L*p+10) :
      weighted k∈orbitSpan S := by
    have hσ (j : ℕ) (hj : 3≤j) (hjmax : j<N+L*p+10) : sigma j∈orbitSpan S := by
      apply Submodule.subset_span
      exact ⟨j, by simp [S, hj, hjmax], rfl⟩
    apply (orbitSpan S).smul_mem
    change (k:ℝ) • sigma k-((k-1:ℕ):ℝ) • sigma (k-1)∈orbitSpan S
    exact (orbitSpan S).sub_mem
      ((orbitSpan S).smul_mem _ (hσ k (by omega) hkmax))
      ((orbitSpan S).smul_mem _ (hσ (k-1) (by omega) (by omega)))
  have hv (i : Fin p) : blockVector s N L i∈orbitSpan S := by
    have hi : L*i.val≤L*p := Nat.mul_le_mul_left L (Nat.le_of_lt i.isLt)
    apply (orbitSpan S).add_mem
    · exact hweighted _ (by omega) (by omega)
    · exact (orbitSpan S).smul_mem _ (hweighted _ (by omega) (by omega))
  intro c
  change (∑ i, c i • blockVector s N L i)∈orbitSpan S
  exact (orbitSpan S).sum_mem fun i _ => (orbitSpan S).smul_mem _ (hv i)

theorem exists_definite_subspace (p : ℕ) (hp : 0<p) (s : ℝ) (hs : s=1 ∨ s= -1) :
    ∃ (S : Finset ℕ) (V : Submodule ℝ AtomicFunctional),
      (∀ l∈S, 3≤l) ∧ V≤orbitSpan S ∧ Module.finrank ℝ V=p ∧
      ∀ μ∈V, μ≠0 → 0<s*kernelForm μ μ := by
  obtain ⟨N, L, hN, _hL, hpos⟩ := exists_definite_blocks p hp s hs
  obtain ⟨S, hS, hmem⟩ := block_vectors_in_finite_orbit_span p N L hN s
  let F := blockCombination p s N L
  have hinj : Function.Injective F := by
    intro c d hcd
    have he : F (c-d)=0 := by rw [map_sub, hcd, sub_self]
    have hc : c-d=0 := by
      by_contra hc
      have h := hpos (c-d) hc
      change 0<s*kernelForm (F (c-d)) (F (c-d)) at h
      rw [he, LinearMap.BilinForm.zero_left, mul_zero] at h
      exact (lt_irrefl 0) h
    exact sub_eq_zero.mp hc
  refine ⟨S, LinearMap.range F, hS, ?_, ?_, ?_⟩
  · intro μ hμ
    obtain ⟨c, rfl⟩ := hμ
    exact hmem c
  · simpa using LinearMap.finrank_range_of_inj hinj
  · intro μ hμ hne
    obtain ⟨c, rfl⟩ := hμ
    apply hpos c
    intro hc
    apply hne
    rw [hc, map_zero]

theorem orbitSpan_mono {S T : Finset ℕ} (hST : S⊆T) : orbitSpan S≤orbitSpan T := by
  apply Submodule.span_mono
  exact Set.image_mono hST

/-- Both signs occur on actual `p`-dimensional subspaces in one finite orbit span. -/
theorem kernel_inertia (p : ℕ) (hp : 0<p) :
    ∃ (S : Finset ℕ) (Vpos Vneg : Submodule ℝ AtomicFunctional),
      (∀ l∈S, 3≤l) ∧ Vpos≤orbitSpan S ∧ Vneg≤orbitSpan S ∧
      Module.finrank ℝ Vpos=p ∧ Module.finrank ℝ Vneg=p ∧
      (∀ μ∈Vpos, μ≠0 → 0<kernelForm μ μ) ∧
      (∀ μ∈Vneg, μ≠0 → kernelForm μ μ<0) := by
  obtain ⟨Spos, Vpos, hSpos, hVpos, hdimpos, hpos⟩ := exists_definite_subspace p hp 1 (Or.inl rfl)
  obtain ⟨Sneg, Vneg, hSneg, hVneg, hdimneg, hneg⟩ := exists_definite_subspace p hp (-1) (Or.inr rfl)
  refine ⟨Spos∪Sneg, Vpos, Vneg, ?_, hVpos.trans (orbitSpan_mono (Finset.subset_union_left)),
    hVneg.trans (orbitSpan_mono (Finset.subset_union_right)), hdimpos, hdimneg, ?_, ?_⟩
  · intro l hl
    rcases Finset.mem_union.mp hl with hl | hl
    · exact hSpos l hl
    · exact hSneg l hl
  · simpa only [one_mul] using hpos
  · intro μ hμ hne
    have h := hneg μ hμ hne
    linarith

end SynchronousBinary.PeriodicKernel
