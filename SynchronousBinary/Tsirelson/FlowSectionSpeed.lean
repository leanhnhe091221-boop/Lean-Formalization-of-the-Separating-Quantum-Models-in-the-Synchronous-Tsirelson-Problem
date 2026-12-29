import SynchronousBinary.Tsirelson.FlowSectionAdjoint
import SynchronousBinary.Tsirelson.WordShiftField

/-! The physical velocity in (7.2) and the ordered field derivative of (9.5). -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
namespace SynchronousBinary.Tsirelson.Physical
open Matrix Word.Shift
open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Generators
variable {p : Block ι} (g : Generators p)

def correction : Mat ι →ₗ[ℂ] Mat ι :=
  (1/2:ℝ) • (∑ j, p.w j • (g.U j).comp ((D (p.s j)).comp (g.T j)))

theorem correction_apply (X : Mat ι) :
    g.correction X = (1/2:ℝ) • ∑ j, p.w j • g.U j (D (p.s j) (g.T j X)) := by
  simp [correction,LinearMap.sum_apply]

def speed (i : Fin 4) : Mat ι →ₗ[ℂ] Mat ι :=
  (D (p.s i)).comp (g.T i + g.correction)

theorem speed_apply (i : Fin 4) (X : Mat ι) :
    g.speed i X = D (p.s i) (g.T i X +
      (1/2:ℝ) • (∑ j, p.w j • g.U j (D (p.s j) (g.T j X)))) := by
  simp only [speed,LinearMap.comp_apply,LinearMap.add_apply,correction_apply]

theorem speed_one (i : Fin 4) : g.speed i 1 = 0 := by simp [speed_apply,g.one]

def dK (a : Parameters) : Mat ι →ₗ[ℂ] Mat ι where
  toFun X := a.derivative p.s (fun i => g.speed i X)
  map_add' X Y := by
    simp only [Parameters.derivative, Parameters.sumPair, Parameters.diffPair,
      map_add,smul_add,smul_sub,mul_add,add_mul,mul_sub,sub_mul]
    abel
  map_smul' z X := by
    simp only [Parameters.derivative, Parameters.sumPair, Parameters.diffPair,map_smul,
      RingHom.id_apply,smul_comm (_:ℝ) z,←smul_add,←smul_sub,smul_mul_assoc,mul_smul_comm]

theorem dK_apply (a : Parameters) (X : Mat ι) :
    g.dK a X = a.derivative p.s (fun i => g.speed i X) := rfl

@[simp] theorem dK_one (a : Parameters) : g.dK a 1 = 0 := by
  simp [dK_apply, speed_one,Parameters.derivative,Parameters.sumPair,Parameters.diffPair]

end Generators
end SynchronousBinary.Tsirelson.Physical
