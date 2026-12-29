import SynchronousBinary.Tsirelson.EmbeddingDiagonal

/-! §12.2. Uniform reduction of the cusp trace to scalar estimates
and the second moment bound. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson.Response.Blocks
open MatrixAnalysis
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
variable {d k : ℕ}

theorem affine (X : CMatrix k) (hx : IsSelfAdjoint X) (a t : ℝ) :
    cfc (fun x : ℝ => a + t * x) X = a • (1 : CMatrix k) + t • X := by
  rw [cfc_add X (fun _ : ℝ => a) (fun x : ℝ => t * x), cfc_const a X hx,
    Algebra.algebraMap_eq_smul_one, cfc_const_mul t (fun x : ℝ => x) X,
    cfc_id' ℝ X hx]

theorem shift (X : CMatrix k) (hx : IsSelfAdjoint X) (ρ : ℝ) :
    cfc (fun x : ℝ => x + ρ) X = X + ρ • (1 : CMatrix k) := by
  rw [cfc_add X (fun x : ℝ => x) (fun _ : ℝ => ρ), cfc_const ρ X hx,
    Algebra.algebraMap_eq_smul_one, cfc_id' ℝ X hx]

theorem energy (X : CMatrix k) (hx : IsSelfAdjoint X) :
    hsNorm X^2 = (normalizedTrace (cfc (fun x : ℝ => x^2) X)).re := by
  rw [hsNorm_eq_sqrt_trace,Real.sq_sqrt, cfc_pow_id X 2 hx,sq,
    ← Matrix.star_eq_conjTranspose,hx.star_eq]
  exact (Complex.nonneg_iff.mp (normalizedTrace_nonneg _ (star_mul_self_nonneg X))).1

theorem average_error [NeZero k] (μ t ρ e : ℝ) (f : ℝ → ℝ) (x : Fin k → ℝ)
    (h : ∀ i, |(f (μ + t * x i) - f μ) / t^2 + (|x i + ρ| - |ρ|)/2| ≤ e * (1 + x i^2)) :
    |((∑ i, f (μ + t * x i)) / k - f μ) / t^2 +
      ((∑ i, |x i + ρ|) / k - |ρ|)/2| ≤ e * (1 + (∑ i, x i^2) / k) := by
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
  have aux := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))
  have ha := div_le_div_of_nonneg_right aux (Nat.cast_nonneg k)
  rw [← Nat.abs_cast (R := ℝ) k,← abs_div, Nat.abs_cast] at ha
  simp only [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at ha
  refine le_trans (le_of_eq ?_) (ha.trans (le_of_eq ?_))
  · apply congrArg abs
    field_simp
  · field_simp

theorem block_error [NeZero k] (X : CMatrix k) (hx : IsSelfAdjoint X) (μ t ρ e : ℝ)
    (f : ℝ → ℝ) (hf : Continuous f)
    (h : ∀ x ∈ spectrum ℝ X, |(f (μ + t*x) - f μ)/t^2 + (|x+ρ| - |ρ|)/2| ≤ e * (1 + x^2)) :
    |((normalizedTrace (cfc f (μ • (1 : CMatrix k) + t • X))).re - f μ) / t^2 +
      ((normalizedTrace (cfc (fun x : ℝ => |x|) (X + ρ • (1 : CMatrix k)))).re - |ρ|)/2| ≤
        e * (1 + hsNorm X^2) := by
  rw [← affine X hx μ t,← shift X hx ρ,← cfc_comp f _ X hx hf.continuousOn,
    ← cfc_comp _ _ X hx,energy X hx]
  simp only [matrix_cfc_trace hx.isHermitian,Function.comp_apply]
  exact average_error μ t ρ e f _ (fun i => h _ (hx.isHermitian.eigenvalues_mem_spectrum_real i))

theorem block_mono {X Y : CMatrix (d*k)} (h : X ≤ Y) (j : Fin d) :
    block X j ≤ block Y j := by
  rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef]
  exact (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).submatrix
    (fun a => finProdFinEquiv (j,a))

theorem block_range (μ : Fin d → ℝ) (t : ℝ) (X : CMatrix (d*k)) (hx : IsSelfAdjoint X)
    (hl : 0 ≤ anchor k μ + t • X)
    (hu : anchor k μ + t • X ≤ (4 : ℝ) • (1 : CMatrix (d*k)))
    (j : Fin d) {x : ℝ} (h : x ∈ spectrum ℝ (block X j)) : μ j + t*x ∈ Set.Icc (0:ℝ) 4 := by
  have he : block (anchor k μ + t • X) j = μ j • (1 : CMatrix k) + t • block X j := by
    ext a b
    rw [anchor_eq]
    simp only [block,Matrix.submatrix_apply,Matrix.add_apply,join_apply,if_true,Matrix.smul_apply]
  have h4 : block ((4:ℝ) • (1 : CMatrix (d*k))) j = algebraMap ℝ (CMatrix k) 4 := by
    ext a b
    simp [block,Algebra.algebraMap_eq_smul_one,Matrix.one_apply]
  have hl' := block_mono hl j
  have hu' := block_mono hu j
  rw [he,← affine _ (block_sa X hx j)] at hl' hu'
  rw [h4] at hu'
  refine ⟨spectrum_nonneg_of_nonneg (a := cfc (fun x : ℝ => μ j + t*x) (block X j)) hl' ?_,
    (cfc_le_algebraMap_iff _ _ _ (by fun_prop) (block_sa X hx j)).mp hu' x h⟩
  rw [cfc_map_spectrum _ _ (block_sa X hx j)]
  exact ⟨x,h,rfl⟩

theorem anchor_value [NeZero k] (hd : 0 < d) (μ : Fin d → ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    (d:ℝ) * (normalizedTrace (cfc f (anchor k μ))).re = ∑ j, f (μ j) := by
  rw [anchor_eq,joined_trace hd _ (fun i => (IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)) f hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : IsSelfAdjoint (0 : CMatrix k) := IsSelfAdjoint.zero _
  have h := cfc_comp f (fun _ : ℝ => μ i) (0 : CMatrix k) hx hf.continuousOn
  rw [cfc_const (μ i) _ hx,Algebra.algebraMap_eq_smul_one] at h
  rw [← h,matrix_cfc_trace hx.isHermitian]
  simp only [Function.comp_apply,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne k)]

theorem anchor_bound (k : ℕ) (μ : Fin d → ℝ) (h : ∀ j, μ j ∈ Set.Icc (0:ℝ) 4) :
    ‖anchor k μ‖ ≤ 4 := by
  rw [anchor,Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  intro i
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h _).1]
  exact (h _).2

end SynchronousBinary.Tsirelson.Response.Blocks
