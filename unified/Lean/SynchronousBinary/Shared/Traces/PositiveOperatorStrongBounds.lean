import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-! Quadratic estimates for positive operators used in monotone strong convergence. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.PositiveOperator
open scoped ComplexOrder Topology
open Filter
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma quadratic_mono {S T : H →L[ℂ] H} (h : S≤T) (x : H) :
    (inner ℂ x (S x)).re≤(inner ℂ x (T x)).re := by
  have hh := ((ContinuousLinearMap.le_def S T).mp h).re_inner_nonneg_right x
  simpa only [sub_apply,inner_sub_right,RCLike.re_eq_complex_re,Complex.sub_re,sub_nonneg] using hh

lemma norm_sq_le_quadratic (T : H →L[ℂ] H) (hT : 0≤T) (x : H) :
    ‖T x‖^2≤‖T‖*(inner ℂ x (T x)).re := by
  let S := CFC.sqrt T
  have hS : IsSelfAdjoint S := (CFC.sqrt_nonneg T).isSelfAdjoint
  have hSS : S*S=T := CFC.sqrt_mul_sqrt_self T hT
  have hx : ‖S x‖^2=(inner ℂ x (T x)).re := by
    calc
      _ = (inner ℂ (S x) (S x)).re := by
        simpa only [RCLike.re_eq_complex_re] using (inner_self_eq_norm_sq (𝕜 := ℂ) (S x)).symm
      _ = (inner ℂ x (S.adjoint (S x))).re := congrArg Complex.re (S.adjoint_inner_right x (S x)).symm
      _ = (inner ℂ x (T x)).re := by
        change (inner ℂ x ((star S*S) x)).re=_
        rw [hS.star_eq,hSS]
  have hn : ‖T x‖≤‖S‖*‖S x‖ := by
    rw [←hSS]
    exact S.le_opNorm (S x)
  have hh := mul_self_le_mul_self (norm_nonneg (T x)) hn
  rw [←sq,←sq,mul_pow,CFC.norm_sqrt T hT,Real.sq_sqrt (norm_nonneg T),hx] at hh
  exact hh

lemma quadratic_le_norm_bound (T : H →L[ℂ] H) (C : ℝ) (hC : ‖T‖≤C) (x : H) :
    (inner ℂ x (T x)).re≤C*‖x‖^2 := by
  calc
    _ ≤ ‖inner ℂ x (T x)‖ := Complex.re_le_norm _
    _ ≤ ‖x‖*‖T x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖*(C*‖x‖) := mul_le_mul_of_nonneg_left (T.le_of_opNorm_le hC x) (norm_nonneg x)
    _ = C*‖x‖^2 := by ring

end SynchronousBinary.PositiveOperator
