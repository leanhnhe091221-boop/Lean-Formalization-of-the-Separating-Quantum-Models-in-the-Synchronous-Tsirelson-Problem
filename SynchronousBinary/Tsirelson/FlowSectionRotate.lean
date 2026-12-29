import SynchronousBinary.Tsirelson.FlowSectionSpeed
import SynchronousBinary.Tsirelson.PhysicalRotate

/-! Equivariance of a prescribed physical section under orthogonal
basis changes. The trace adjoint transforms by the same rule, so this
applies also to the correction term of (7.2) and the field derivative. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace SynchronousBinary.Tsirelson.Physical
open Matrix
variable {n : ℕ}
local notation "M" => Mat (Rigid.Site n)

namespace Rotation
def act (U : Rigid.Mat n) : M →ₗ[ℂ] M where
  toFun X := cplx Uᵀ * X * cplx U
  map_add' X Y := by rw [mul_add,add_mul]
  map_smul' c X := by rw [mul_smul_comm,smul_mul_assoc,RingHom.id_apply]

variable (U : Rigid.Mat n)

theorem act_smul (a : ℝ) (X : M) : act U (a • X) = a • act U X := by
  change cplx Uᵀ * (a • X) * cplx U = a • (cplx Uᵀ * X * cplx U)
  rw [mul_smul_comm,smul_mul_assoc]

theorem act_star (X : M) : act U (star X) = star (act U X) := by
  change cplx Uᵀ * star X * cplx U = star (cplx Uᵀ * X * cplx U)
  rw [star_mul,star_mul,star_cplx,star_cplx,transpose_transpose,mul_assoc]

theorem act_adj (X Y : M) : (act U X * Y).trace = (X * act Uᵀ Y).trace := by
  change (cplx Uᵀ * X * cplx U * Y).trace = (X * (cplx Uᵀᵀ * Y * cplx Uᵀ)).trace
  rw [transpose_transpose,mul_assoc,mul_assoc,trace_mul_comm (cplx Uᵀ)]
  simp only [mul_assoc]

variable (hu : Uᵀ * U = 1)
include hu

theorem inv : cplx Uᵀ * cplx U = 1 := by rw [←map_mul,hu,map_one]
theorem inv' : cplx U * cplx Uᵀ = 1 := mul_eq_one_comm.mp (inv U hu)

theorem act_one : act U 1 = 1 := by
  change cplx Uᵀ * 1 * cplx U = 1
  rw [mul_one,inv U hu]

theorem act_mul (X Y : M) : act U (X*Y) = act U X * act U Y := by
  change cplx Uᵀ * (X*Y) * cplx U = (cplx Uᵀ * X * cplx U) * (cplx Uᵀ * Y * cplx U)
  rw [mul_assoc (cplx Uᵀ * X),←mul_assoc (cplx U),←mul_assoc (cplx U),inv' U hu,one_mul]
  simp only [mul_assoc]

theorem act_D (s X : M) : act U (D s X) = D (act U s) (act U X) := by
  rw [D_apply,D_apply,map_sub,act_mul U hu,act_mul U hu]

theorem act_inv (X : M) : act U (act Uᵀ X) = X := by
  change cplx Uᵀ * (cplx Uᵀᵀ * X * cplx Uᵀ) * cplx U = X
  rw [transpose_transpose,←mul_assoc,←mul_assoc,inv U hu,one_mul,mul_assoc,inv U hu,mul_one]

theorem act_trace (X : M) : (act U X).trace = X.trace := by
  change (cplx Uᵀ * X * cplx U).trace = X.trace
  rw [trace_mul_cycle,inv' U hu,one_mul]

theorem act_E (X : M) : act U (E X) = E (act U X) := by
  rw [E_apply,E_apply,map_smul,act_one U hu,act_trace U hu]

theorem ortho : Uᵀᵀ * Uᵀ = 1 := by rw [transpose_transpose,mul_eq_one_comm.mp hu]

end Rotation

open Rotation

def Block.rotate (p : Block (Rigid.Site n)) (U : Rigid.Mat n) (hu : Uᵀ * U = 1) :
    Block (Rigid.Site n) where
  s i := act U (p.s i)
  w := p.w
  b := p.b
  weights := p.weights
  self i := by rw [IsSelfAdjoint,←act_star,(p.self i).star_eq]
  sq i := by rw [←act_mul U hu,p.sq,act_one U hu]
  tr i := by rw [act_trace U hu,p.tr]
  balance := by
    simp only [←act_smul,←map_sum,p.balance]
    rw [act_smul,act_one U hu]
  irreducible X h := by
    have H (i : Fin 4) : Commute (act Uᵀ X) (p.s i) := by
      have hh := congrArg (act Uᵀ) (h i).eq
      have e : act Uᵀ (act U (p.s i)) = p.s i := by
        simpa only [transpose_transpose] using act_inv Uᵀ (ortho U hu) (p.s i)
      change act Uᵀ X * p.s i = p.s i * act Uᵀ X
      simpa only [act_mul Uᵀ (ortho U hu),e] using hh
    obtain ⟨c,hc⟩ := p.irreducible _ H
    refine ⟨c, ?_⟩
    simpa only [act_inv U hu,map_smul,act_one U hu] using congrArg (act U) hc


open Word.Shift
open scoped Matrix.Norms.L2Operator

theorem Block.rotate_s (p : Block (Rigid.Site n)) (U : Rigid.Mat n) (hu : Uᵀ * U = 1)
    (i : Fin 4) : (p.rotate U hu).s i = act U (p.s i) := rfl

theorem Block.rotate_w (p : Block (Rigid.Site n)) (U : Rigid.Mat n) (hu : Uᵀ * U = 1)
    (i : Fin 4) : (p.rotate U hu).w i = p.w i := rfl

namespace Generators
variable {p : Block (Rigid.Site n)} (g : Generators p) (U : Rigid.Mat n) (hu : Uᵀ * U = 1)

def rotate : Generators (p.rotate U hu) where
  T i := (act U).comp ((g.T i).comp (act Uᵀ))
  one i := by simp only [LinearMap.comp_apply,act_one Uᵀ (ortho U hu),g.one,map_zero]
  star_T i X := by simp only [LinearMap.comp_apply,act_star,g.star_T,map_neg]
  lift X := by
    change (∑ i, p.w i • D (act U (p.s i)) (act U (g.T i (act Uᵀ X)))) = X - E X
    simp only [←act_D U hu,←act_smul,←map_sum,g.lift,map_sub,act_E U hu,act_inv U hu]

theorem rotate_T (i : Fin 4) (X : M) :
    (g.rotate U hu).T i X = act U (g.T i (act Uᵀ X)) := rfl

theorem rotate_U (i : Fin 4) (X : M) :
    (g.rotate U hu).U i X = act U (g.U i (act Uᵀ X)) := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro Y
  rw [←adj,rotate_T,act_adj,adj]
  rw [trace_mul_comm,←act_adj U,trace_mul_comm]


theorem rotate_speed (i : Fin 4) (X : M) :
    (g.rotate U hu).speed i X = act U (g.speed i (act Uᵀ X)) := by
  have e (Z : M) : act Uᵀ (act U Z) = Z := by
    simpa only [transpose_transpose] using act_inv Uᵀ (ortho U hu) Z
  simp only [speed_apply,rotate_T,rotate_U,Block.rotate_s,Block.rotate_w,←act_D U hu,e]
  rw [act_D U hu]
  simp only [map_add,act_smul,map_sum]

theorem rotate_dK (a : Parameters) (X : M) :
    (g.rotate U hu).dK a X = cplx Uᵀ * g.dK a (cplx U * X * cplx Uᵀ) * cplx U := by
  have e : cplx U * X * cplx Uᵀ = act Uᵀ X := by
    change _ = cplx Uᵀᵀ * X * cplx Uᵀ
    rw [transpose_transpose]
  rw [e]
  change _ = act U (g.dK a (act Uᵀ X))
  simp only [dK_apply,rotate_speed,Block.rotate_s,Parameters.derivative,Parameters.sumPair,
    Parameters.diffPair,map_add,map_sub,act_smul,act_mul U hu]

end Generators
end SynchronousBinary.Tsirelson.Physical
