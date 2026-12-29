import SynchronousBinary.Tsirelson.ResponseDaggerTangent

/-! The full physical Hessian and the diagonal observation. In the Hessian
the anticommutator with the ambient gradient times the reflection accounts
for the second derivative of the projection constraint. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Full
open MatrixAnalysis Matrix Band
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {d : ℕ} {R : Tuple d}

/-- Summation followed by the diagonal in the basis with spectral projections E. -/
def observe (R : Tuple d) (E : Fin d → CMatrix d) : Tangent R →ₗ[ℝ] Coords d where
  toFun x := WithLp.toLp 2 (fun k => (trace (E k * ∑ i, val x i)).re)
  map_add' x y := by
    ext k
    change (trace (E k * ∑ i, val (x+y) i)).re =
      (trace (E k * ∑ i, val x i)).re + (trace (E k * ∑ i, val y i)).re
    rw [map_add]
    simp only [Pi.add_apply,Finset.sum_add_distrib,mul_add,trace_add,Complex.add_re]
  map_smul' t x := by
    ext k
    change (trace (E k * ∑ i, val (t • x) i)).re = t * (trace (E k * ∑ i, val x i)).re
    simp only [map_smul,Pi.smul_apply,← Finset.smul_sum,mul_smul_comm,trace_smul,Complex.smul_re,
      smul_eq_mul]

theorem observe_apply (E : Fin d → CMatrix d) (x : Tangent R) (k : Fin d) :
    observe R E x k = (trace (E k * ∑ i, val x i)).re := rfl

theorem action_add (c : Edges) (R G u v : Tuple d) (i : Fin 4) :
    Lift.action c R G (u + v) i = Lift.action c R G u i + Lift.action c R G v i := by
  simp only [Lift.action,Pi.add_apply,Finset.sum_add_distrib,smul_add,mul_add,add_mul]
  abel

theorem action_smul (c : Edges) (R G u : Tuple d) (t : ℝ) (i : Fin 4) :
    Lift.action c R G (t • u) i = t • Lift.action c R G u i := by
  simp only [Lift.action,Pi.smul_apply,smul_add,Finset.smul_sum,mul_smul_comm,smul_mul_assoc,
    smul_comm t]

def hessForm (c : Edges) (R G : Tuple d) (x : Tangent R) : Tangent R →ₗ[ℝ] ℝ where
  toFun y := ∑ i, (trace (Lift.action c R G (val x) i * val y i)).re
  map_add' y z := by
    simp only [map_add,Pi.add_apply,mul_add,trace_add,Complex.add_re,Finset.sum_add_distrib]
  map_smul' t y := by
    simp only [map_smul,Pi.smul_apply,mul_smul_comm,trace_smul,Complex.smul_re,smul_eq_mul,
      Finset.mul_sum,RingHom.id_apply]

/-- The Riesz representative for the full tangent space. -/
def hessian (c : Edges) (R G : Tuple d) : Tangent R →ₗ[ℝ] Tangent R where
  toFun x := (InnerProductSpace.toDual ℝ (Tangent R)).symm (hessForm c R G x).toContinuousLinearMap
  map_add' x y := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_add_left,InnerProductSpace.toDual_symm_apply,InnerProductSpace.toDual_symm_apply,
      InnerProductSpace.toDual_symm_apply]
    simp only [LinearMap.coe_toContinuousLinearMap',hessForm,LinearMap.coe_mk,AddHom.coe_mk,
      map_add,action_add,add_mul,trace_add,Complex.add_re,Finset.sum_add_distrib]
  map_smul' t x := by
    apply ext_inner_right ℝ
    intro v
    rw [real_inner_smul_left,InnerProductSpace.toDual_symm_apply,InnerProductSpace.toDual_symm_apply]
    simp only [LinearMap.coe_toContinuousLinearMap',hessForm,LinearMap.coe_mk,AddHom.coe_mk,
      map_smul,action_smul,smul_mul_assoc,trace_smul,Complex.smul_re,smul_eq_mul,
      Finset.mul_sum,RingHom.id_apply]

theorem hessian_pair (c : Edges) (R G : Tuple d) (x y : Tangent R) :
    ⟪hessian c R G x,y⟫ = ∑ i, (trace (Lift.action c R G (val x) i * val y i)).re :=
  InnerProductSpace.toDual_symm_apply

theorem hessian_expansion (c : Edges) (R G : Tuple d) (x y : Tangent R) :
    ⟪hessian c R G x,y⟫ =
      (trace ((∑ i, val x i) * ∑ i, val y i)).re +
      (∑ i, ∑ j, c i j * (trace (val x j * val y i)).re) +
      ∑ i, (trace (G i * (1-R i-R i) *
        (val x i * val y i + val y i * val x i))).re := by
  have he (D X Y : CMatrix d) :
      trace ((D * X + X * D) * Y) = trace (D * (X * Y + Y * X)) := by
    rw [add_mul,trace_add,mul_add,trace_add,trace_mul_cycle (X) D Y,
      mul_assoc D X Y,trace_mul_comm (Y * X) D]
  rw [hessian_pair]
  simp only [Lift.action,add_mul,trace_add,Complex.add_re,Finset.sum_add_distrib]
  congr 1
  · congr 1
    · rw [Finset.mul_sum,trace_sum,Complex.re_sum]
    · simp only [Finset.sum_mul,trace_sum,Complex.re_sum,smul_mul_assoc,trace_smul,
        Complex.smul_re,smul_eq_mul]
  · rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [←Complex.add_re,←trace_add,← add_mul,he]

theorem hessian_symm {c : Edges} (hc : ∀ i j, c i j = c j i) (R G : Tuple d) :
    (hessian c R G).IsSymmetric := by
  intro x y
  rw [real_inner_comm _ x, hessian_expansion,hessian_expansion]
  congr 1
  · congr 1
    · rw [trace_mul_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hc,trace_mul_comm]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_comm]

end SynchronousBinary.Tsirelson.Response.Full
