import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fin.VecNotation

/-! Fixed six-parameter coefficients for the four-projection argument. -/
noncomputable section
namespace SynchronousBinary.FourGraded

/-- The paper's symmetric weights, with zero diagonal. -/
def sixWeights {R : Type*} [Zero R] (a : Fin 6 → R) : Fin 4 → Fin 4 → R :=
  ![![0,a 0,a 1,a 2], ![a 0,0,a 3,a 4],
    ![a 1,a 3,0,a 5], ![a 2,a 4,a 5,0]]

/-- The six unordered off-diagonal pairs; adding a diagonal coefficient of
one does not change any commutator relation. -/
def sixCoefficients : Fin 4 → Fin 4 → MvPolynomial (Fin 6) ℚ :=
  ![![1,MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2],
    ![MvPolynomial.X 0,1,MvPolynomial.X 3,MvPolynomial.X 4],
    ![MvPolynomial.X 1,MvPolynomial.X 3,1,MvPolynomial.X 5],
    ![MvPolynomial.X 2,MvPolynomial.X 4,MvPolynomial.X 5,1]]

end SynchronousBinary.FourGraded
