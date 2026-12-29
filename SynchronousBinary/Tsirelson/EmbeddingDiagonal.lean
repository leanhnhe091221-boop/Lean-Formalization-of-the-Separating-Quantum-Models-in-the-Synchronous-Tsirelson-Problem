import SynchronousBinary.Tsirelson.EmbeddingBlocks
import SynchronousBinary.Tsirelson.CornerPhase
import SynchronousBinary.Tsirelson.ResponseCorner

/-! §12.2. Removing off-diagonal blocks in a normalized trace.
Control depends only on the second moment of the velocity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson.Response.Blocks
open MatrixAnalysis Rigid.LinearRepair
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
variable {d k : ℕ}

theorem block_energy (hd : 0 < d) (Z : CMatrix (d*k)) :
    ∑ i, hsNorm (block Z i)^2 ≤ (d:ℝ) * hsNorm Z ^ 2 := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [hsNorm_sq,Nat.cast_mul,← Finset.sum_div]
  rw [div_mul_eq_div_div,← mul_div_assoc,mul_div_cancel₀ _ hd']
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← finProdFinEquiv.sum_comp (fun i => ∑ j, ‖Z i j‖ ^ 2),Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => ?_
  rw [← finProdFinEquiv.sum_comp (fun j => ‖Z (finProdFinEquiv (i,a)) j‖ ^ 2),
    Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun j => ∑ b, ‖Z (finProdFinEquiv (i,a)) (finProdFinEquiv (j,b))‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem joined_trace (hd : 0 < d) (X : Fin d → CMatrix k)
    (hx : ∀ i, IsSelfAdjoint (X i)) (f : ℝ → ℝ) (hf : Continuous f) :
    (d:ℝ) * (normalizedTrace (cfc f (join d k X))).re =
      ∑ i, (normalizedTrace (cfc f (X i))).re := by
  rw [join_cfc X hx f hf,Complex.div_natCast_re,Complex.re_sum]
  exact mul_div_cancel₀ _ (by exact_mod_cast hd.ne')

theorem eliminate (hd : 0 < d) (μ : Fin d → ℝ) (hi : Function.Injective μ)
    (Z : CMatrix (d*k)) (hZ : IsSelfAdjoint Z)
    {L : ℝ} (hL : 0 ≤ L) (hg : ∀ i j, i ≠ j → |(μ i - μ j)⁻¹| ≤ L)
    (f : ℝ → ℝ) (hf : Continuous f) {c : ℝ} (hc : 0 ≤ c)
    (hlip : ∀ x y, |f x - f y| ≤ c * |x-y|) :
    |(d:ℝ) * (normalizedTrace (cfc f (anchor k μ + Z))).re -
      ∑ i, (normalizedTrace (cfc f (μ i • (1 : CMatrix k) + block Z i))).re| ≤
      d * (c * ((4 * ‖anchor k μ‖ * L^2 + 2 * L) * hsNorm Z^2)) := by
  have h := matrix_trace_first_order (anchor k μ) Z (skew μ Z)
    (anchor_sa k μ) hZ (skew_star μ Z hZ) f c hc hlip
  have hsum : anchor k μ + Z + (skew μ Z * anchor k μ - anchor k μ * skew μ Z) =
      join d k (fun i => μ i • (1 : CMatrix k) + block Z i) := by
    rw [add_assoc,cancel μ hi,anchor_eq]
    exact (map_add (join d k) (fun i => μ i • (1 : CMatrix k)) (block Z)).symm
  rw [hsum] at h
  rw [← joined_trace hd (fun i => μ i • (1 : CMatrix k) + block Z i)
      (fun i => ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)).add (block_sa Z hZ i)) f hf,
    ← mul_sub,abs_mul,Nat.abs_cast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hc)
  have hK := skew_bound μ Z hL hg
  simp only [matrixTrace_norm] at hK ⊢
  calc
    _ ≤ 4 * ‖anchor k μ‖ * (L * hsNorm Z)^2 + 2 * (L * hsNorm Z) * hsNorm Z := by
      have hz := hsNorm_nonneg Z
      have hn := hsNorm_nonneg (skew μ Z)
      gcongr
    _ = _ := by ring

end SynchronousBinary.Tsirelson.Response.Blocks
