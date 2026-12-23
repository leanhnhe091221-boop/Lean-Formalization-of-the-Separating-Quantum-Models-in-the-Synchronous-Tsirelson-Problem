import SynchronousBinary.Shared.Correlations.SpatialTensorEstimate

/-! The dimension factor in the growth criterion: a contractive bilinear
evaluation is bounded by dimension times the concrete spatial operator norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
open Module
open scoped TensorProduct InnerProductSpace
variable {I H K E F G : Type*} [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

omit [FiniteDimensional ℂ E] in
theorem coordinate_operator_norm_le {n : ℕ} (e : Basis (Fin n) ℂ E)
    (he : ∀ i x, ‖e.repr x i‖ ≤ ‖x‖)
    (π : E →ₗᵢ[ℂ] (H →L[ℂ] H)) (a : I → E) (b : I → K →L[ℂ] K) (i : Fin n) :
    ‖∑ j, e.repr (a j) i • b j‖ ≤ ‖spatialSum (fun j => π (a j)) b‖ := by
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (𝕜 := ℂ)
    (T := ∑ j, e.repr (a j) i • b j) (norm_nonneg (spatialSum (fun j => π (a j)) b))
  intro ζ η hζ hη
  let x : E := ∑ j, ⟪η, b j ζ⟫_ℂ • a j
  have hx : π x = ∑ j, ⟪η, b j ζ⟫_ℂ • π (a j) := by simp [x]
  have hi : ⟪η, (∑ j, e.repr (a j) i • b j) ζ⟫_ℂ = e.repr x i := by
    simp only [x, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      smul_eq_mul, sum_apply, smul_apply,
      inner_sum, inner_smul_right]
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    (⟪(∑ j, e.repr (a j) i • b j) ζ, η⟫_ℂ).re =
        (e.repr x i).re := (inner_re_symm (𝕜 := ℂ) _ _).trans (congrArg Complex.re hi)
    _ ≤ ‖e.repr x i‖ := Complex.re_le_norm _
    _ ≤ ‖x‖ := he i x
    _ = ‖∑ j, ⟪η, b j ζ⟫_ℂ • π (a j)‖ := by rw [← hx, π.norm_map]
    _ ≤ ‖spatialSum (fun j => π (a j)) b‖ * ‖η‖ * ‖ζ‖ := spatialSum_slice_norm _ _ _ _
    _ = ‖spatialSum (fun j => π (a j)) b‖ := by rw [hη,hζ]; ring

omit [FiniteDimensional ℂ E] in
theorem coordinate_norm_le_spatial {n : ℕ} (e : Basis (Fin n) ℂ E)
    (he : ∀ i x, ‖e.repr x i‖ ≤ ‖x‖)
    (π : E →ₗᵢ[ℂ] (H →L[ℂ] H)) (ρ : F →ₗᵢ[ℂ] (K →L[ℂ] K))
    (a : I → E) (b : I → F) (i : Fin n) :
    ‖∑ j, e.repr (a j) i • b j‖ ≤ ‖spatialSum (fun j => π (a j)) (fun j => ρ (b j))‖ := by
  rw [← ρ.norm_map]
  simpa only [map_sum, map_smul] using coordinate_operator_norm_le e he π a (fun j => ρ (b j)) i

omit [FiniteDimensional ℂ E] in
theorem bilinear_sum_basis {n : ℕ} (e : Basis (Fin n) ℂ E)
    (R : E →ₗ[ℂ] F →ₗ[ℂ] G) (a : I → E) (b : I → F) :
    (∑ j, R (a j) (b j)) = ∑ i, R (e i) (∑ j, e.repr (a j) i • b j) := by
  classical
  calc
    (∑ j, R (a j) (b j)) = ∑ j, ∑ i, e.repr (a j) i • R (e i) (b j) := by
      apply Finset.sum_congr rfl
      intro j _
      conv_lhs => rw [← e.sum_repr (a j)]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    _ = ∑ i, R (e i) (∑ j, e.repr (a j) i • b j) := by
      rw [Finset.sum_comm]
      simp only [map_sum, map_smul]

theorem bilinear_norm_le_dimension_spatial
    (π : E →ₗᵢ[ℂ] (H →L[ℂ] H)) (ρ : F →ₗᵢ[ℂ] (K →L[ℂ] K))
    (R : E →ₗ[ℂ] F →ₗ[ℂ] G) (hR : ∀ x y, ‖R x y‖ ≤ ‖x‖*‖y‖)
    (a : I → E) (b : I → F) :
    ‖∑ j, R (a j) (b j)‖ ≤
      (Module.finrank ℂ E : ℝ) * ‖spatialSum (fun j => π (a j)) (fun j => ρ (b j))‖ := by
  obtain ⟨e,he,hcoord⟩ := exists_unit_basis_coordinates (E := E)
  rw [bilinear_sum_basis e R a b]
  apply (norm_sum_le _ _).trans
  calc
    (∑ i, ‖R (e i) (∑ j, e.repr (a j) i • b j)‖) ≤
        ∑ _i : Fin (Module.finrank ℂ E),
          ‖spatialSum (fun j => π (a j)) (fun j => ρ (b j))‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply (hR _ _).trans
      exact (mul_le_mul (he i) (coordinate_norm_le_spatial e hcoord π ρ a b i)
        (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    _ = _ := by simp

end SynchronousBinary.GrowthAnalysis
