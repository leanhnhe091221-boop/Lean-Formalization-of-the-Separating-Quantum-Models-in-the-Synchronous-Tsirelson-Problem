import SynchronousBinary.Tsirelson.ResponseDaggerForm

/-! A transversal solution of the linearized stationarity equations
solves the full normal equation, including imaginary tangent directions. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Full
open MatrixAnalysis Matrix Band
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {d : ℕ}

section Normal
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [FiniteDimensional ℝ T] {H : T →ₗ[ℝ] T} {L : T →ₗ[ℝ] Coords d}

def unit (k : Fin d) : Coords d := EuclideanSpace.single k 1

theorem adjoint_unit (L : T →ₗ[ℝ] Coords d) (k : Fin d) (x : T) :
    ⟪L.adjoint (unit k),x⟫ = L x k := by
  rw [L.adjoint_inner_left,unit,EuclideanSpace.inner_single_left,map_one,one_mul]

theorem ker_le_of_solutions (hH : H.IsSymmetric) (w : Fin d → T)
    (hn : ∀ k, H (w k) = L.adjoint (unit k)) : H.ker ≤ L.ker := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  ext k
  rw [←adjoint_unit,←hn,hH,hx,inner_zero_right]
  rfl

/-- Equality of each column, independently of which solution was used. -/
theorem dagger_column (hH : H.IsSymmetric) (w : Fin d → T)
    (hn : ∀ k, H (w k) = L.adjoint (unit k)) (k : Fin d) :
    (L.comp ((dagger H).comp L.adjoint)) (unit k) = L (w k) := by
  have hk := ker_le_of_solutions hH w hn
  have he := (dagger_lifts hH hk) (unit k)
  rw [LinearMap.comp_apply]
  apply sub_eq_zero.mp
  rw [←map_sub,←LinearMap.mem_ker]
  exact hk (by rw [LinearMap.mem_ker,map_sub,he,hn,sub_self])

end Normal

theorem normal_trace {R M v : CMatrix d} (hr : R*R = R)
    (hc : Commute M R) (hv : R*v + v*R = v) : trace (M*v) = 0 := by
  let u := bracket v R
  have he : bracket u R = v := tangent_generator R v hr hv
  calc
    _ = trace (M * (u * R - R * u)) := congrArg (fun x => trace (M*x)) he.symm
    _ = 0 := by
      rw [mul_sub,trace_sub,←mul_assoc,trace_mul_comm (M*u) R,←mul_assoc R M u,
        ←hc.eq,mul_assoc,sub_self]

theorem normal_equation (c : Edges) (R G : Tuple d) (E : Fin d → CMatrix d)
    (hr : ∀ i, R i * R i = R i) (k : Fin d) (w : Tangent R)
    (hc : ∀ i, Commute (Lift.action c R G (val w) i - E k) (R i)) :
    hessian c R G w = (observe R E).adjoint (unit k) := by
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_unit,observe_apply,hessian_pair,Finset.mul_sum,trace_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := normal_trace (hr i) (hc i) (val_mem v i).2
  rw [sub_mul,trace_sub,sub_eq_zero] at hh
  rw [hh]

