import SynchronousBinary.NormalTracialMomentModels
import SynchronousBinary.Tsirelson.BalancedSemialgebraic
import SynchronousBinary.Tsirelson.NonclosureFinite
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.Convex.Combination

/-! A direct algebraic-curve test for Corollary 3.4. Averaging over the
permutations sends a scalar-sum face into the quadratic curve below.
It suffices to exclude irrational positive shifts of the scalar sum.
This removes any reliance on a quantifier-elimination theorem. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
set_option maxHeartbeats 1200000

/-- Constant diagonal and constant off-diagonal matrix. -/
def uniformFourMoments (a b : ℝ) : Moments (Fin 4) :=
  fun i j => if i = j then a else b

theorem uniformFourMoments_diag (a b : ℝ) :
    (∑ i, uniformFourMoments a b i i) = 4 * a := by
  simp [uniformFourMoments]

theorem uniformFourMoments_total (a b : ℝ) :
    (∑ i, ∑ j, uniformFourMoments a b i j) = 4 * a + 12 * b := by
  have h (i j : Fin 4) : uniformFourMoments a b i j = (if i = j then a-b else 0) + b := by
    by_cases h : i = j <;> simp [uniformFourMoments, h]
  simp only [h, Finset.sum_add_distrib, Fintype.sum_ite_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

lemma reindex_mem_D {m : Moments (Fin 4)} (hm : m ∈ D 4) (σ : Equiv.Perm (Fin 4)) :
    (fun i j => m (σ i) (σ j)) ∈ D 4 := by
  obtain ⟨r⟩ := hm
  exact ⟨{ r with projections := fun i => r.projections (σ i)
                  isProjection := fun i => r.isProjection (σ i)
                  moments := fun i j => r.moments (σ i) (σ j) }⟩

theorem uniform_of_scalar_moments {m : Moments (Fin 4)} (hm : m ∈ D 4) {a : ℝ}
    (hd : ∑ i, m i i = a) (hs : ∑ i, ∑ j, m i j = a ^ 2) :
    uniformFourMoments (a/4) (a*(a-1)/12) ∈ D 4 := by
  let G := Equiv.Perm (Fin 4)
  let w : ℝ := (Fintype.card G : ℝ)⁻¹
  have hw : (∑ _ : G, w) = 1 := by
    have hp : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    simp [w, hp]
  let N (σ : G) : Moments (Fin 4) := fun i j => m (σ i) (σ j)
  let M := ∑ σ : G, w • N σ
  have hM : M ∈ D 4 := by
    have hc : Convex ℝ (D 4) := normal_tracial_moments_compact_convex.2
    exact hc.sum_mem (w := fun _ => w) (z := N)
      (fun _ _ => by dsimp [w]; positivity) hw (fun σ _ => reindex_mem_D hm σ)
  have hmij (i j : Fin 4) : M i j = ∑ σ : G, w * m (σ i) (σ j) := by
    simp only [M, N, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hinv (τ : G) (i j : Fin 4) : M (τ i) (τ j) = M i j := by
    rw [hmij, hmij]
    exact Equiv.sum_comp (Equiv.mulRight τ) (fun σ : G => w * m (σ i) (σ j))
  have hdM : (∑ i, M i i) = a := by
    simp_rw [hmij]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ : G, w * a := by
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [← Finset.mul_sum, Equiv.sum_comp σ (fun k => m k k), hd]
      _ = a := by rw [← Finset.sum_mul, hw, one_mul]
  have hsM : (∑ i, ∑ j, M i j) = a^2 := by
    simp_rw [hmij]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ : G, w * a^2 := by
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        simp_rw [← Finset.mul_sum, fun i => Equiv.sum_comp σ (m (σ i))]
        rw [Equiv.sum_comp σ (fun k => ∑ j, m k j), hs]
      _ = a^2 := by rw [← Finset.sum_mul, hw, one_mul]
  have he : M = uniformFourMoments (M 0 0) (M 0 1) := by
    funext i j
    by_cases hij : i = j
    · subst j
      simp only [uniformFourMoments, if_true]
      have h := hinv (Equiv.swap 0 i) 0 0
      rw [Equiv.swap_apply_left] at h
      exact h
    · let e := Equiv.swap i 0
      have hz : e j ≠ 0 := by
        rw [← show e i = 0 from Equiv.swap_apply_left _ _]
        exact e.injective.ne (Ne.symm hij)
      have hs' := hinv (Equiv.swap (e j) 1) 0 (e j)
      rw [Equiv.swap_apply_of_ne_of_ne hz.symm (by decide), Equiv.swap_apply_left] at hs'
      simp only [uniformFourMoments, if_neg hij]
      rw [← hinv e i j, show e i = 0 from Equiv.swap_apply_left _ _]
      exact hs'.symm
  rw [he, uniformFourMoments_diag] at hdM
  rw [he, uniformFourMoments_total] at hsM
  have h0 : M 0 0 = a/4 := by linarith only [hdM]
  have h1 : M 0 1 = a*(a-1)/12 := by linarith only [hdM,hsM]
  rwa [he, h0, h1] at hM

/-- Coordinate system using all sixteen entries, allowing the matrix
symmetry to be imposed by polynomial equalities. -/
def fourCoordinates (m : Moments (Fin 4)) (p : Fin 4 × Fin 4) : ℝ := m p.1 p.2

open Polynomial
theorem nonsemialgebraic_of_scalar_sums
    (hex : ∀ t : ℝ, 0 < t → Irrational t →
      uniformFourMoments ((2+t)/4) ((2+t)*(2+t-1)/12) ∉ D 4)
    (hs : ∀ d : ℕ, 0 < d → ∃ m ∈ D 4, (∑ i, m i i) = 2 + 1/(d:ℝ) ∧
      (∑ i, ∑ j, m i j) = (2 + 1/(d:ℝ)) ^ 2) :
    ¬ SemialgebraicIn fourCoordinates (D 4) := by
  let γ (t : ℝ) := uniformFourMoments ((2+t)/4) ((2+t)*(2+t-1)/12)
  let q (p : Fin 4 × Fin 4) : Polynomial ℝ := if p.1 = p.2 then (C 2+X)*C (1/4)
    else (C 2+X)*(C 2+X-1)*C (1/12)
  have hγ (t : ℝ) (p : Fin 4 × Fin 4) : fourCoordinates (γ t) p = (q p).eval t := by
    by_cases h : p.1 = p.2 <;> simp [fourCoordinates,γ,q,uniformFourMoments,h] <;> ring
  apply not_semialgebraic_of_curve fourCoordinates _ γ q hγ
  · intro ε hε
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨m,hm,hd,h⟩ := hs (n+1) (by omega)
    refine ⟨1/((n+1:ℕ):ℝ), ⟨by positivity, by simpa using hn⟩, ?_⟩
    exact uniform_of_scalar_moments hm hd h
  · exact hex

end SynchronousBinary.Tsirelson
