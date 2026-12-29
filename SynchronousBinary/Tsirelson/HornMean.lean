import SynchronousBinary.Tsirelson.HornApprox

/-! The first moment error controls the dimension deficit in flag balancing. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open scoped ComplexOrder CStarAlgebra
open TracialUltrapower

theorem grid_mean {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {D : ℕ} (τ : A →ₚ[ℂ] ℂ) (h1 : τ 1 = 1) (E : Fin 3 → Partition A (D+1))
    {δ : ℝ} (h : ‖τ.toPreGNS ((∑ j, (E j).grid) - 1)‖ ≤ δ) :
    1 - δ ≤ ∑ j, ∑ a, (τ ((E j).P a)).re * ((a.val : ℝ) / D) := by
  have he := (abs_le.mp ((Complex.abs_re_le_norm _).trans
    ((norm_trace_le_traceTwoNorm τ h1 _).trans h))).1
  rw [map_sub,h1,Complex.sub_re,Complex.one_re] at he
  have hv : 1 - δ ≤ (τ (∑ j, (E j).grid)).re := by linarith
  refine hv.trans_eq ?_
  simp only [Partition.grid,Partition.diag,map_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← Complex.coe_smul, map_smul,smul_eq_mul, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm]

end SynchronousBinary.Tsirelson.Weighted.Horn
