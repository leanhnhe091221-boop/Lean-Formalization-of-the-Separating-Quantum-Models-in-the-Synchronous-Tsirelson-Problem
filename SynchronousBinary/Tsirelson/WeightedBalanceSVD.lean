import Mathlib.Analysis.InnerProductSpace.NormDet

/-! Singular directions and the volume of projection onto selected
coordinates, used in finite-dimensional flag balancing. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Balance
open Module LinearMap
set_option maxHeartbeats 450000

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

abbrev idx (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  Fin (finrank ℂ H)

def axis (g : H →ₗ[ℂ] E) : OrthonormalBasis (idx H) ℂ H :=
  g.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

theorem singular_inner (g : H →ₗ[ℂ] E) (i : idx H) (x : H) :
    inner ℂ (g (axis g i)) (g x) =
      (g.singularValues i : ℂ)^2 * inner ℂ (axis g i) x := by
  rw [← adjoint_inner_left, ← LinearMap.comp_apply, axis,
      g.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl i,
      ← g.sq_singularValues_fin rfl i, inner_smul_left]
  simp

theorem singular_norm (g : H →ₗ[ℂ] E) (i : idx H) :
    ‖g (axis g i)‖ = g.singularValues i := by
  have h := singular_inner g i (axis g i)
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    (axis g).orthonormal.1 i] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (g.singularValues_nonneg _)).mp
  simpa [sq] using congrArg Complex.re h

theorem contraction_volume (g : H →ₗ[ℂ] E) (h : ∀ x, ‖g x‖ ≤ ‖x‖) :
    g.normDet ≤ 1 := by
  rw [g.normDet_eq_prod_singularValues,← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_le_one (fun i _ => g.singularValues_nonneg _) ?_
  intro i _
  rw [← singular_norm g i]
  exact (h _).trans_eq ((axis g).orthonormal.1 i)

theorem singular_frame (g : H ≃ₗ[ℂ] H) :
    ∃ u : idx H → H, Orthonormal ℂ u ∧ ∀ i x, inner ℂ (u i) (g x) =
      (g.toLinearMap.singularValues i : ℂ) * inner ℂ (axis g.toLinearMap i) x := by
  let f := g.toLinearMap
  let a (i : idx H) : ℂ := (f.singularValues i : ℂ)
  have ha (i) : a i ≠ 0 := Complex.ofReal_ne_zero.mpr
    ((f.injective_iff_forall_lt_finrank_singularValues_pos.mp g.injective) i i.isLt).ne'
  let u (i : idx H) := (a i)⁻¹ • f (axis f i)
  have hu (i x) : inner ℂ (u i) (f x) = a i * inner ℂ (axis f i) x := by
    have hc : starRingEnd ℂ ((a i)⁻¹) = (a i)⁻¹ := by simp [a]
    unfold u
    rw [inner_smul_left,hc,singular_inner]
    change (a i)⁻¹ * (a i^2 * _) = _
    rw [sq, mul_assoc, inv_mul_cancel_left₀ (ha i)]
  refine ⟨u,orthonormal_iff_ite.mpr ?_,hu⟩
  intro i j
  change inner ℂ (u i) ((a j)⁻¹ • f (axis f j)) = _
  rw [inner_smul_right, hu,orthonormal_iff_ite.mp (axis f).orthonormal]
  split
  · subst j; simp [ha]
  · simp

end SynchronousBinary.Tsirelson.Weighted.Balance
