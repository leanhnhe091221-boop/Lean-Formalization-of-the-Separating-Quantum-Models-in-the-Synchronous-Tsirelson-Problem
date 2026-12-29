import SynchronousBinary.MatrixMomentTopology
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Section 3.4. Fixed-size matrix moments are compact. Away from the
balanced diagonal, the identity (3.9) forces the realizing sizes of a
convergent sequence to stabilize. -/

noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace SynchronousBinary.Tsirelson

/-- Full-matrix projection moments at one fixed size. -/
def fixedSizeMoments (ι : Type*) (d : ℕ) : Set (Moments ι) :=
  {M | ∃ P : ι → Matrix (Fin d) (Fin d) ℂ,
    (∀ i, IsMatrixProjection (P i)) ∧ M = matrixMoments P}

theorem fixedSizeMoments_compact (ι : Type*) (d : ℕ) :
    IsCompact (fixedSizeMoments ι d) := by
  let A := Matrix (Fin d) (Fin d) ℂ
  let S : Set (ι → A) := {P | ∀ i, IsMatrixProjection (P i)}
  have hc : IsClosed S := by
    simp only [S, Set.ofPred_forall]
    refine isClosed_iInter fun i => ?_
    have hi : Continuous (fun P : ι → A => P i) := continuous_apply i
    exact (isClosed_eq (hi.mul hi) hi).inter (isClosed_eq hi.star hi)
  have hk : IsCompact S := by
    apply (isCompact_pi_infinite (fun _ : ι =>
      isCompact_closedBall (0 : A) 1)).of_isClosed_subset hc
    intro P hP i
    have hp : IsStarProjection (P i) := isStarProjection_iff'.mpr (hP i)
    simpa only [Metric.mem_closedBall, dist_zero_right] using hp.norm_le _
  have hm : Continuous (matrixMoments : (ι → A) → Moments ι) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (Complex.continuous_re.comp
      ((continuous_apply i).mul (continuous_apply j)).matrix_trace).div_const _
  have he : fixedSizeMoments ι d = matrixMoments '' S := by
    ext M
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  rw [he]
  exact hk.image hm

/-- Discreteness in (3.9). The limit is required to be unbalanced, but no
such assumption is needed on any particular coordinate in the sequence. -/
theorem unbalanced_sizes_stabilize {M : Moments (Fin 4)}
    (hM : ∃ i, M i i ≠ 1 / 2)
    (N : ℕ → Moments (Fin 4)) (hlim : Tendsto N atTop (𝓝 M))
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (hid : ∀ n, ∑ i, (N n i i - 1 / 2)^2 = 1 / (d n : ℝ)^2) :
    ∃ k : ℕ, 0 < k ∧ (∀ᶠ n in atTop, d n = k) ∧
      ∑ i, (M i i - 1 / 2)^2 = 1 / (k : ℝ)^2 := by
  let F : Moments (Fin 4) → ℝ := fun X => ∑ i, (X i i - 1 / 2)^2
  have hf : Continuous F := by
    refine continuous_finsetSum _ fun i _ => ?_
    fun_prop
  have hpos : 0 < F M := by
    obtain ⟨i, hi⟩ := hM
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
  have hF : Tendsto (fun n => F (N n)) atTop (𝓝 (F M)) :=
    (hf.tendsto _).comp hlim
  have hs : Tendsto (fun n => ((d n ^ 2 : ℕ) : ℝ)) atTop (𝓝 (F M)⁻¹) := by
    apply (hF.inv₀ hpos.ne').congr'
    exact Eventually.of_forall fun n => by
      change (F (N n))⁻¹ = _
      rw [show F (N n) = _ from hid n]
      simp
  obtain ⟨n₀, hn₀⟩ := Metric.cauchySeq_iff'.mp hs.cauchySeq 1 one_pos
  have he : ∀ᶠ n in atTop, d n = d n₀ := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have h := hn₀ n hn
    rw [Real.dist_eq, abs_lt] at h
    apply Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)
    have h₁ : d n ^ 2 < d n₀ ^ 2 + 1 := by exact_mod_cast
      (show ((d n ^ 2 : ℕ) : ℝ) < ((d n₀ ^ 2 : ℕ) : ℝ) + 1 by linarith)
    have h₂ : d n₀ ^ 2 < d n ^ 2 + 1 := by exact_mod_cast
      (show ((d n₀ ^ 2 : ℕ) : ℝ) < ((d n ^ 2 : ℕ) : ℝ) + 1 by linarith)
    exact Nat.le_antisymm (Nat.le_of_lt_succ h₁) (Nat.le_of_lt_succ h₂)
  refine ⟨d n₀, hd n₀, he, tendsto_nhds_unique hF ?_⟩
  apply tendsto_nhds_of_eventually_eq
  exact he.mono fun n hn => (hid n).trans (by rw [hn])

/-- The rank-identity locus of full-matrix moments gains no unbalanced
points on passage to the closure, even if the original sizes are unbounded. -/
theorem unbalanced_limit_realization {M : Moments (Fin 4)}
    (hM : ∃ i, M i i ≠ 1 / 2)
    (happrox : M ∈ closure {N : Moments (Fin 4) | ∃ d : ℕ, 0 < d ∧
      N ∈ fixedSizeMoments (Fin 4) d ∧ ∑ i, (N i i - 1 / 2)^2 = 1 / (d : ℝ)^2}) :
    ∃ d : ℕ, 0 < d ∧ M ∈ fixedSizeMoments (Fin 4) d ∧
      ∑ i, (M i i - 1 / 2)^2 = 1 / (d : ℝ)^2 := by
  obtain ⟨N, hN, hlim⟩ := mem_closure_iff_seq_limit.mp happrox
  change ∀ n, ∃ d : ℕ, 0 < d ∧ N n ∈ fixedSizeMoments (Fin 4) d ∧
    ∑ i, (N n i i - 1 / 2)^2 = 1 / (d : ℝ)^2 at hN
  choose d hd hr hid using hN
  obtain ⟨k, hk, he, hdist⟩ := unbalanced_sizes_stabilize hM N hlim d hd hid
  refine ⟨k, hk, (fixedSizeMoments_compact _ _).isClosed.mem_of_tendsto hlim ?_, hdist⟩
  exact he.mono fun n hn => hn ▸ hr n

end SynchronousBinary.Tsirelson
