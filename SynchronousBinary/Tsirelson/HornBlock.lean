import SynchronousBinary.Tsirelson.HornBlockBound
import SynchronousBinary.Tsirelson.HornGirth
import SynchronousBinary.Tsirelson.HornKernel

/-! Turn the high-girth kernel estimate into a rectangular matrix of
scalar multiples of the spectral cuts. The dilation has four times the
row dimension, which accounts for the factor 4 in the trace tolerance. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open scoped ComplexOrder CStarAlgebra
open Block
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

theorem block_rank {η ε : ℝ} {N D₀ : ℕ}
    (hk : KernelEstimate (η/4) ε N D₀) (_hε : 0 < ε)
    {D : ℕ} (hD : 0 < D) (hle : D₀ ≤ D)
    {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (τ : B →ₚ[ℂ] ℂ) (hτ : τ 1 = 1) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (E : Fin 3 × Fin D → B) (he : ∀ q, IsStarProjection (E q))
    (h : ‖τ.toPreGNS ((1/(D:ℝ)) • (∑ q, E q) - 1)‖ ≤ ε) :
    BlockRank τ E η := by
  classical
  obtain ⟨G,hG,hgf,u,hu,hinj⟩ := finite_girth (Edge D) N
  let _ : NeZero D := ⟨hD.ne'⟩
  let _ : DecidableEq G := Classical.typeDecidableEq G
  let X := fun i => rep (entry E u i)
  have hsq : ∑ i, X i * X i = rep (diag (G := G) E (mean E)) := by
    simp only [X,← map_mul,← map_sum,sum_sq E he u hu hD,diag]
  refine ⟨G,hgf,inferInstance,inferInstance, Matrix.of (coeff u),?_⟩
  intro K hK hcarry hnull
  have hb : (amp τ (rep (corner K))).re ≤ η/4 := by
    refine hk (amp τ) (amp_one τ hτ ht) (amp_tr τ hτ ht) hle X (rep (diag E 1))
      (rep (corner K)) ?_ ?_ ?_ (diag_proj_le E he) ?_ ?_ ((corner_proj hK).map rep) ?_ ?_
    · intro i
      change star (rep _) = rep _
      rw [← map_star,entry_star E he u hu]
    · intro i
      unfold X
      rw [← map_mul,← map_mul,entry_cube E he u hu,rep_real]
      rfl
    · intro v w hv hw hv' hw' hne
      exact label_ortho τ u (edge E) v w (fun eq => hne (hinj ⟨hv,hv'⟩ ⟨hw,hw'⟩ eq))
    · rw [hsq]
      exact diag_mean_le E hD he
    · rw [hsq]
      exact (diag_error E τ hD _).trans h
    · rw [hsq, ← map_mul,diag,corner_diag E hcarry]
    · unfold X
      rw [← map_sum,← map_mul,corner_kernel E u he hu hK hnull,map_zero]
  rw [corner_sum,div_le_iff₀ (by positivity)] at hb
  exact hb.trans_eq (by ring)

/-- The tolerance and lower bound on the number of cuts are independent
of both the tracial algebra and the particular projections. -/
theorem block_rank_uniform {η : ℝ} (hη : 0 < η) :
    ∃ (ε : ℝ) (D₀ : ℕ), 0 < ε ∧ 0 < D₀ ∧ ∀ {D : ℕ}, D₀ ≤ D →
      ∀ {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
        (τ : B →ₚ[ℂ] ℂ), τ 1 = 1 → (∀ a b, τ (a*b) = τ (b*a)) →
        ∀ E : Fin 3 × Fin D → B, (∀ q, IsStarProjection (E q)) →
        ‖τ.toPreGNS ((1/(D:ℝ)) • (∑ q, E q) - 1)‖ ≤ ε → BlockRank τ E η := by
  obtain ⟨ε,N,D₀,hε,hD₀,hk⟩ := kernel_estimate (show 0 < η/4 by positivity)
  exact ⟨ε,D₀,hε,hD₀,fun {_} hle {_} _ _ _ => block_rank hk hε (hD₀.trans_le hle) hle⟩

end SynchronousBinary.Tsirelson.Weighted.Horn
