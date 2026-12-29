import SynchronousBinary.Tsirelson.FiveReady
import SynchronousBinary.Tsirelson.ThresholdFiveScalar

/-! Removing the scalar-sum constraint within the five-projection test class and passing to the limit in the filler cost. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open Word Finset Filter
open scoped ComplexOrder

open scoped Topology
namespace Positions
variable (n d : ℕ) (C : Fin 5 → Fin 5 → ℝ) (t : Fin 5 → ℝ)
    (b : Fin 4 → ℝ) (ℓ : ℝ)

theorem approx_affine (hn : 1 ≤ n) (hd : 0 < d) (hm : Fintype.card (Pads (K n)) ≤ d)
    (ht : t 4 = 0) (hT : PositionTransferFive C t) (X : Moments (K n))
    (r : NormalTracialRealization X) (hf : VonNeumannFactor.IsFactor r.algebra)
    (htest : Five.Ready (Five.space r)) :
    ∃ Y : Moments (K n), MatrixApproximable Y ∧
      core n C t b ℓ Y ≤ core n C t b ℓ X + residual n d C t (Fintype.card (Pads (K n))) := by
  obtain ⟨E, Q, η, hfac, hat, hQ, htQ, hη, hη', hsum⟩ :=
    scalarize_in_class r (S := Five.Ready) (fun h => htest.inClass h) hf
  let P := fun i => E.π (r.projections i)
  let U := assemble n d P (pad n d hm Q)
  have hu : ∀ i, IsStarProjection (U i) := assemble_proj _ _ _ _
    (fun i => (r.isProjection i).map E.π) (pad_proj n d hm _ hQ)
  let W (i j : J n d) := (E.trace (U i * U j)).re
  have he : η < Fintype.card (J n d) := by
    rw [card]
    simp only [K, Fintype.card_sum, Fintype.card_fin] at hη'
    have hm' : (Fintype.card (Pads (K n)):ℝ) ≤ d := by exact_mod_cast hm
    push_cast at hη' ⊢
    unfold K at hm'
    linarith
  have hs : ∑ i, U i = (η:ℂ) • 1 := by
    rw [show U = _ from rfl, assemble_sum, pad_sum]
    exact hsum
  have hz (k : Fin (lengths n d 1+1)) (hk : 0 < k.val) : U ⟨1,k⟩ = 0 := by
    change Fin (n+1) at k
    cases k using Fin.cases with
    | zero => exact (Nat.lt_irrefl 0 hk).elim
    | succ k => exact assemble_skip n d P _ k
  obtain ⟨Y, hY, hzY, hle⟩ := hT (lengths n d) rfl hn (show n < n+d by omega) rfl rfl
    (free n d C t ℓ) (f n d C t b ℓ) (f_diff n d C t b ℓ ht)
    η hη he W (E.realize U hu) hfac hat hs hz
  refine ⟨restrict n d Y, restrict_approx n d hY,
    (drop_score n d C t b ℓ Y hd ht (matrixApproximable_admissible _ hY) hzY).trans
      (hle.trans ?_)⟩
  have hskip (k : Fin n) (u : J n d) :
      W (skip n d k) u = 0 ∧ W u (skip n d k) = 0 := by
    simp only [W, U, assemble_skip, zero_mul, mul_zero, map_zero, Complex.zero_re, and_self]
  have hkeep : restrict n d W = X := by
    funext i j
    simp only [restrict, W, U, assemble_keep, P, ← map_mul, E.pres, r.moments]
    rfl
  rw [split_score n d C t b ℓ W hskip ht, hkeep]
  refine add_le_add le_rfl (extras_bound n d hm C t W ?_ ?_)
  · intro j hj v
    simp only [W, U, assemble_aux, pad_off n d hm Q j hj, mul_zero, map_zero, Complex.zero_re]
  · intro i
    simp only [W, U, assemble_aux, pad_on, (hQ i).isIdempotentElem.eq, htQ]
    norm_num

/-- Transfer of (11.3), without any sign, strictness, or monotonicity constraints. -/
theorem release_five (ht : t 4 = 0) (hT : PositionTransferFive C t) : CoreTransferFive C t := by
  intro n hn b ℓ X r hf htest
  let m := Fintype.card (Pads (K n))
  have hne : {Y : Moments (K n) | MatrixApproximable Y}.Nonempty := by
    obtain ⟨Y, hy, _⟩ := approx_affine n (m+1) C t b ℓ hn (Nat.succ_pos _) (Nat.le_succ _) ht hT X r hf htest
    exact ⟨Y, hy⟩
  obtain ⟨Y, hy, hmin⟩ := matrixApproximable_isCompact.exists_isMinOn hne
    (core_continuous n C t b ℓ).continuousOn
  refine ⟨Y, hy, ?_⟩
  have lim : Tendsto (fun d => core n C t b ℓ X + residual n d C t m)
      atTop (𝓝 (core n C t b ℓ X)) := by
    simpa only [add_zero] using (residual_limit n C t m).const_add (core n C t b ℓ X)
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop m] with d hd hm
  obtain ⟨Z, hz, hle⟩ := approx_affine n d C t b ℓ hn hd hm ht hT X r hf htest
  exact (hmin hz).trans hle

theorem approx_five (hn : 1 ≤ n) (hd : 0 < d) (hm : Fintype.card (Pads (K n)) ≤ d)
    (ht : t 4 = 0) (hT : PositionTransferFive C t) (X : Moments (K n))
    (r : NormalTracialRealization X) (hf : VonNeumannFactor.IsFactor r.algebra)
    (htest : AmplificationTest r.trace 5) :
    ∃ Y : Moments (K n), MatrixApproximable Y ∧
      core n C t b ℓ Y ≤ core n C t b ℓ X + residual n d C t (Fintype.card (Pads (K n))) :=
  approx_affine n d C t b ℓ hn hd hm ht hT X r hf (.inl htest)

end Positions
end SynchronousBinary.Tsirelson.Threshold
