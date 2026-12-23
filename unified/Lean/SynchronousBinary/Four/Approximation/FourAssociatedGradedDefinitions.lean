import SynchronousBinary.Four.Approximation.FourGradedDefinitions

/-! The actual quotient of successive projection word spaces, including
degree zero with the convention F₋₁ = 0. -/
noncomputable section
namespace SynchronousBinary.FourGraded
open FourWordSpan
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

def lowerWordSpace (P : Fin 4 → A) : ℕ → Submodule K A
  | 0 => ⊥
  | k + 1 => wordSpace P k

abbrev AssociatedWordDegree (P : Fin 4 → A) (k : ℕ) :=
  wordSpace (K := K) P k ⧸
    (lowerWordSpace (K := K) P k).comap (wordSpace (K := K) P k).subtype

end SynchronousBinary.FourGraded
