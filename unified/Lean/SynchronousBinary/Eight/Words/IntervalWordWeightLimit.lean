import SynchronousBinary.Eight.Words.IntervalWordWeightDefinitions
import SynchronousBinary.Eight.Words.IntervalWordKernelLimit
import SynchronousBinary.Eight.Kernels.KernelWeightMixtures
import Mathlib.Topology.Order.Lattice

namespace SynchronousBinary.IntervalWord
open Filter PeriodicKernel
open scoped Topology BigOperators

theorem intervalWeight_tendsto {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 3≤l) (hp : ∀ j l, l∈S → 0≤p j l)
    (hsum : ∀ j, ∑ l∈S, p j l=1) (z : ℝ) (hz : 0<z)
    (hnorm : ∀ j, periodMixture S (p j) (fun x => 1+rho x)=z) (i j : Fin m) :
    Tendsto (fun R : ℕ => intervalWeight S p R i j) atTop
      (𝓝 (kernelForm (periodMixture S (p i)) (periodMixture S (p j))/z^2)) := by
  have hi := empirical_normalization_tendsto S p hS hp hsum i
  have hj := empirical_normalization_tendsto S p hS hp hsum j
  rw [hnorm i] at hi
  rw [hnorm j] at hj
  have he := (empirical_kernel_tendsto S p hS hp hsum i j).div (hi.mul hj) (mul_ne_zero hz.ne' hz.ne')
  rw [pow_two]
  apply he.congr
  intro R
  simp only [Pi.div_apply,intervalWeight,intervalNormalization]

theorem maxWeightError_tendsto {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (Q : Fin m → Fin m → ℝ) (c₀ α : ℝ)
    (h : ∀ i j, Tendsto (fun R : ℕ => intervalWeight S p R i j) atTop (𝓝 (c₀+α*Q i j))) :
    Tendsto (maxWeightError hm S p Q c₀ α) atTop (𝓝 0) := by
  have hne : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
    ⟨(⟨0,hm⟩,⟨0,hm⟩),Finset.mem_univ _⟩
  have he := Filter.Tendsto.finset_sup'_nhds_apply hne (fun ij _ =>
    ((h ij.1 ij.2).sub_const (c₀+α*Q ij.1 ij.2)).abs)
  simp only [sub_self,abs_zero,Finset.sup'_const] at he
  exact he.congr (fun _ => rfl)

theorem exists_encoding_weights (m : ℕ) (hm : 0<m) (Q : Fin m → Fin m → ℝ)
    (hQ : ∀ i j, Q i j=Q j i) :
    ∃ (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (z c₀ α : ℝ),
      S.Nonempty ∧ (∀ l∈S, 3≤l) ∧ (∀ j l, l∈S → 0≤p j l) ∧
      (∀ j, ∑ l∈S, p j l=1) ∧ 0<z ∧ 0<α ∧
      (∀ j, Tendsto (fun R : ℕ => intervalNormalization S p R j) atTop (𝓝 z)) ∧
      Tendsto (maxWeightError hm S p Q c₀ α) atTop (𝓝 0) := by
  classical
  obtain ⟨S,a,z,c₀,α,hne,hS,ha,hsum,hz,hα,hnorm,hpair⟩ := weight_mixtures m Q hQ
  let p := fun (j : Fin m) (l : ℕ) => if hl : l∈S then a j ⟨l,hl⟩ else 0
  have hp : ∀ j l, l∈S → 0≤p j l := by
    intro j l hl
    simpa only [p,dif_pos hl] using (ha j ⟨l,hl⟩).le
  have hpsum (j : Fin m) : ∑ l∈S, p j l=1 := by
    rw [← Finset.sum_coe_sort S (p j)]
    simpa [p] using hsum j
  have hμ (j : Fin m) : periodMixture S (p j)=mixture S (a j) := by
    ext f
    rw [periodMixture_apply,mixture_apply,← Finset.sum_coe_sort S (fun l => p j l*sigma l f)]
    apply Finset.sum_congr rfl
    intro l _
    simp [p]
  have hn (j : Fin m) : periodMixture S (p j) (fun x => 1+rho x)=z := by rw [hμ,hnorm]
  refine ⟨S,p,z,c₀,α,hne,hS,hp,hpsum,hz,hα,?_,?_⟩
  · intro j
    have ht := empirical_normalization_tendsto S p hS hp hpsum j
    rwa [hn] at ht
  · apply maxWeightError_tendsto hm S p Q c₀ α
    intro i j
    have ht := intervalWeight_tendsto S p hS hp hpsum z hz hn i j
    rwa [hμ i,hμ j,hpair] at ht

end SynchronousBinary.IntervalWord
