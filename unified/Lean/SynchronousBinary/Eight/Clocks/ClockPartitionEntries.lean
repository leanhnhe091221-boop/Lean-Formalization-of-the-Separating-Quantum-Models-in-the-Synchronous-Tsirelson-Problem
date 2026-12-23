import SynchronousBinary.Eight.Clocks.ClockPartitionDefinitions
import Mathlib.Tactic.Module

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace SynchronousBinary.ClockPartition
open Matrix
variable {K J A : Type*} [Fintype K] [Fintype J] [DecidableEq J] [CStarAlgebra A]

/-- The entries of an actual scalar column embedding, over any C-star algebra. -/
lemma column_compression_entry (b : K → J) (t : K → ℝ) (g : Matrix J J A) (i k : K) :
    let V : Matrix K J A := fun r j => if b r=j then (t r:ℂ) • (1:A) else 0
    (V*g*Vᴴ) i k=((t i*t k:ℝ):ℂ) • g (b i) (b k) := by
  dsimp only
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,star_smul,apply_ite,
    smul_mul_assoc,mul_smul_comm,smul_smul,← Complex.ofReal_mul,Complex.coe_smul,mul_ite,smul_ite,mul_comm]

variable {I : Type*} [Fintype I]

lemma compression_entry (p : I → J) (x : I → ℝ) (g : Matrix J J A) (i k : I ⊕ I) :
    compression p x g i k=((coefficient p x i*coefficient p x k:ℝ):ℂ) •
      g (Sum.elim p p i) (Sum.elim p p k) :=
  column_compression_entry _ _ _ _ _

lemma compression_horizontal_vertical (p : I → J) (x : I → ℝ) (g : Matrix J J A) (i k : I) :
    compression p x g (Sum.inl i) (Sum.inr k)=
      ((-(scale p x (p i)*Real.sqrt (SynchronousBinary.rho (x k))*scale p x (p k)):ℝ):ℂ) •
        g (p i) (p k) := by
  rw [compression_entry]
  simp only [coefficient,Sum.elim_inl,Sum.elim_inr]
  congr 2
  ring

end SynchronousBinary.ClockPartition
