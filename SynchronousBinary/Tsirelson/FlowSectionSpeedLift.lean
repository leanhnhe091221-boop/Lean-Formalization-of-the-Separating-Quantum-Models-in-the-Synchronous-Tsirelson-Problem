import SynchronousBinary.Tsirelson.FlowSectionGenerators
import SynchronousBinary.Tsirelson.FlowSectionSpeed
import SynchronousBinary.Tsirelson.WordShiftPhysical
import SynchronousBinary.Tsirelson.ResponseGaugeDeriv

/-! The amplified velocity and the visible derivative are precisely
the amplifications of their physical complex linear maps. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
namespace SynchronousBinary.Tsirelson.Physical
open Matrix Response
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Word.Shift
open scoped Matrix.Norms.L2Operator
namespace Generators
variable [Nonempty ι] {p : Block ι} (g : Generators p)
  {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem direction_eq (X : Big ι A) (i : Fin 4) :
    direction (g.frame A) X i = amplify (g.speed i) X := by
  rw [direction, Frame.C_anchor]
  change bracket (amplify (g.T i) X + (1/2:ℝ) •
    ∑ j, p.w j • amplify (g.U j) (bracket (amplify (g.T j) X) (tensor (p.s j) 1)))
      (tensor (p.s i) 1) = _
  apply slice_ext
  intro φ
  simp only [slice_D,map_add,LinearMap.map_smul_of_tower,map_sum,slice_amplify,g.speed_apply]

theorem eval_eq (a : Parameters) (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] :
    a.eval (g.frame A).s = tensor (a.eval p.s) (1:A) := by
  have hs (i : Fin 4) : (g.frame A).s i = tensor (p.s i) (1:A) := rfl
  simp only [Parameters.eval,Parameters.sumPair,Parameters.diffPair,hs,←tensor_smul,
    ←tensor_add,←tensor_sub,tensor_mul,one_mul]

theorem derivative_eq (a : Parameters) (X : Big ι A) :
    a.derivative (g.frame A).s (direction (g.frame A) X) = amplify (g.dK a) X := by
  have hs (i : Fin 4) : (g.frame A).s i = tensor (p.s i) (1:A) := rfl
  have hp : a.sumPair (g.frame A).s = tensor (a.sumPair p.s) (1:A) := by
    simp only [Parameters.sumPair,hs,tensor_add,tensor_smul]
  have hh (i j) : a.diffPair (g.frame A).s i j = tensor (a.diffPair p.s i j) (1:A) := by
    simp only [Parameters.diffPair,hs,tensor_sub,tensor_smul]
  apply slice_ext
  intro φ
  simp only [Parameters.derivative,hp,hh,slice_amplify,map_add,LinearMap.map_smul_of_tower,
    slice_left,slice_right]
  simp only [dK_apply,Parameters.derivative,Parameters.sumPair,Parameters.diffPair,
    map_add,map_sub,LinearMap.map_smul_of_tower,direction_eq,slice_amplify]

theorem direction_bound (X : Big ι A) (i : Fin 4) :
    ‖direction (g.frame A) X i‖ ≤ mass (g.speed i) * ‖X‖ := by
  rw [direction_eq]
  exact amplify_bound (g.speed i) X

end Generators
end SynchronousBinary.Tsirelson.Physical
