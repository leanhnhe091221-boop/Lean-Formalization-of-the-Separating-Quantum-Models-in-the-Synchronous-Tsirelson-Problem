import SynchronousBinary.Eight.Clocks.ClockMomentDefinitions

noncomputable section
namespace SynchronousBinary.ClockScalar
variable {I : Type*} [Fintype I] [DecidableEq I]

def allSix (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (i₀ : I) :
    Fin 6 → Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  ![p x (Equiv.refl I),q x (Equiv.refl I),p x π,q x π,B e,Z x π e i₀]

end SynchronousBinary.ClockScalar
