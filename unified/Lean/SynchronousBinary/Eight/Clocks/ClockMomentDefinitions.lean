import SynchronousBinary.Eight.Clocks.ClockScalarDefinitions
import Mathlib.Data.Fin.VecNotation

noncomputable section
namespace SynchronousBinary.ClockScalar
variable {I : Type*} [Fintype I] [DecidableEq I]

def firstFive (x : I → ℝ) (π : I ≃ I) (e : I → Bool) :
    Fin 5 → Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  ![p x (Equiv.refl I),q x (Equiv.refl I),p x π,q x π,B e]

end SynchronousBinary.ClockScalar
