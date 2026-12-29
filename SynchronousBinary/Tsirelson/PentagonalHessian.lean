import SynchronousBinary.Tsirelson.PentagonalDirections
import SynchronousBinary.Tsirelson.PentagonalBasis

/-! Equality of the matrix test in Appendix B with the five-site
chain Hessian of (13.5), on the commutant of the multiplier. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.AppendixB

open Band
open scoped Matrix
variable {u : Inputs} {c : Edges}

theorem remove_center (V K J Y : Phys) (a : ℝ) :
    ((V - (K - a • 1)) * commR J Y).trace = ((V-K) * commR J Y).trace := by
  rw [show V - (K - a • 1) = V - K + a • 1 by abel,add_mul,Matrix.trace_add,smul_mul_assoc,one_mul,Matrix.trace_smul,
    commR,Matrix.trace_sub,Matrix.trace_mul_comm J Y,sub_self,smul_zero,add_zero]

theorem sim_commR (X Y : Phys) :
    sim (Response.bracket X Y) = commR (sim X) (sim Y) := by
  rw [Response.bracket, map_sub,map_mul,map_mul,commR]

theorem commR_sum (J D P : Phys) :
    commR J (commR J D) + (commR J P + commR J P) =
      commR J (commR J D + (2:ℝ) • P) := by
  simp only [commR,two_smul,mul_add,add_mul]
  abel

theorem commute_pull (hc : u.c = coeffs c) (X : Phys)
    (hk : realK u * X = X * realK u) :
    KPhys 2 c * sim.symm X = sim.symm X * KPhys 2 c := by
  apply sim.injective
  rw [←sim_centeredK hc,centeredK,map_sub,map_smul,map_one,sub_mul,mul_sub,
    smul_mul_assoc,mul_smul_comm,one_mul,mul_one] at hk
  rw [map_mul,map_mul,AlgEquiv.apply_symm_apply]
  exact sub_left_inj.mp hk

theorem sim_rawK (hc : u.c = coeffs c) :
    realK u = sim (KPhys 2 c) - ((KPhys 2 c).trace / 5) • (1 : Phys) := by
  rw [←sim_centeredK hc,centeredK,map_sub,map_smul,map_one]

theorem eval_two (u : Inputs) : two.eval u = 2 := by
  norm_num [two,eval_rat]

theorem mPhys_eq (hc : u.c = coeffs c) (X : Phys) (ht : X.trace = 0)
    (hk : realK u * X = X * realK u) :
    mPhys 2 c (sim.symm X) = hess u X X := by
  let Y := sim.symm X
  have hy : sim Y = X := sim.apply_symm_apply _
  have htr : Y.trace = 0 := by rw [←sim_trace,hy,ht]
  have hY : Y = Response.bracket (chainJ (DPhys 2) Y) (DPhys 2) + chainP Y + chainQ Y :=
    chain_decomp _ (xPhys_injective 2) Y
  let ρ : Phys →ₗ[ℝ] ℝ := Matrix.traceLinearMap _ _ _
  have he (Z : Phys) : ρ Z = (sim Z).trace := (sim_trace Z).symm
  have hv := Response.chain_second_derivative ρ (fun A B => Matrix.trace_mul_comm A B)
    (leftEdge c) (rightEdge c) (leftCross c) (rightCross c) (mixedCross c)
    (KPhys 2 c) (chainJ (DPhys 2) Y) (DPhys 2) (TPhys 2) (RPhys 2)
    (rootT (DPhys 2) (TPhys 2) Y) (rootR (bPhys 2) (DPhys 2) (RPhys 2) Y)
    (chainP Y) (chainQ Y) Y hY (commute_pull hc X hk)
  refine hv.symm.trans ?_
  simp only [hess,he,map_mul,map_add,map_sub,map_smul,sim_P,sim_Q Y htr,sim_J u,sim_D u,
    sim_commR,sim_rootT,sim_rootR Y htr,sim_T u,sim_R u,hy,commR_sum,eval_two,
    eval_p hc,eval_q hc,eval_h hc,eval_lam hc,eval_nu hc,sim_rawK hc,
    remove_center,←sim_V hc]
