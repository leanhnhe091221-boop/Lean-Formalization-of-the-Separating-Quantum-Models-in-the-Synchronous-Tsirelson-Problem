import SynchronousBinary.Tsirelson.WeightedBalanceSVD

/-! The volume on a subspace bounds each projected minor in singular axes. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Balance
open Module LinearMap
set_option maxHeartbeats 450000

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def coordinates {ι : Type} [Fintype ι] (u : ι → H) :
    H →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun x := WithLp.toLp 2 (fun i => inner ℂ (u i) x)
  map_add' x y := by ext; simp [inner_add_right]
  map_smul' c x := by ext; simp [inner_smul_right]

omit [FiniteDimensional ℂ H] in
theorem coordinates_volume {ι : Type} [Fintype ι] (u : ι → H)
    (hu : Orthonormal ℂ u) (f : E →ₗ[ℂ] H) :
    ((coordinates u).comp f).normDet ≤ f.normDet := by
  rw [normDet_comp]
  refine mul_le_of_le_one_left f.normDet_nonneg (contraction_volume _ ?_)
  intro x
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.norm_sq_eq]
  exact hu.sum_inner_products_le x.val

def minor (V : Submodule ℂ H) (v : idx V → H) : Matrix (idx V) (idx V) ℂ :=
  Matrix.of fun i j => inner ℂ (v i) ((stdOrthonormalBasis ℂ V j).val)


omit [FiniteDimensional ℂ H] in
theorem minor_entries (f : E →ₗ[ℂ] H) (v : idx E → H) :
    ((coordinates v).comp f).normDet = ‖(Matrix.of fun i j =>
      inner ℂ (v i) (f (stdOrthonormalBasis ℂ E j))).det‖ := by
  rw [normDet_eq_norm_det_toMatrix _ (stdOrthonormalBasis ℂ E) (EuclideanSpace.basisFun _ ℂ)]
  congr 2
  ext i j
  rw [LinearMap.toMatrix_apply]
  exact EuclideanSpace.basisFun_repr (idx E) ℂ ((coordinates v) (f (stdOrthonormalBasis ℂ E j))) i

theorem minor_positive (V : Submodule ℂ H) (v : idx V → H)
    (h : Function.Injective (fun x : V => fun j => inner ℂ (v j) x.val)) :
    0 < ‖(minor V v).det‖ := by
  have hi : Function.Injective ((coordinates v).comp V.subtype) := by
    intro x y he
    exact h (congrArg (fun z : EuclideanSpace ℂ (idx V) => z.ofLp) he)
  change 0 < ‖(Matrix.of fun i j =>
    inner ℂ (v i) (V.subtype (stdOrthonormalBasis ℂ V j))).det‖
  rw [← minor_entries]
  exact (normDet_nonneg _).lt_of_ne' (mt normDet_eq_zero_iff_ker_ne_bot.mp
    (not_not.mpr (ker_eq_bot.mpr hi)))


theorem minor_le (g : H ≃ₗ[ℂ] H) (V : Submodule ℂ H) (s : idx V → idx H)
    (hs : Function.Injective s) :
    (∏ i, g.toLinearMap.singularValues (s i)) * ‖(minor V (axis g.toLinearMap ∘ s)).det‖ ≤
    (g.toLinearMap.comp V.subtype).normDet := by
  obtain ⟨u,hu,he⟩ := singular_frame g
  have h := coordinates_volume _ (hu.comp s hs) (g.toLinearMap.comp V.subtype)
  rw [minor_entries] at h
  simp only [Function.comp_apply, LinearMap.comp_apply,LinearEquiv.coe_coe,
    Submodule.subtype_apply, he] at h
  erw [Matrix.det_mul_column (fun i => (g.toLinearMap.singularValues (s i) : ℂ))
    (minor V (axis g.toLinearMap ∘ s)), norm_mul, norm_prod] at h
  simpa only [Complex.norm_real,Real.norm_of_nonneg (g.toLinearMap.singularValues_nonneg _)]
    using h

end SynchronousBinary.Tsirelson.Weighted.Balance
