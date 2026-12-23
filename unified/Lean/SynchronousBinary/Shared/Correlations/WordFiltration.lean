import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Evaluation and the increasing span of words of bounded length. -/
noncomputable section
namespace SynchronousBinary.FourWordSpan
variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

def wordValue {ι : Type*} (x : ι → A) (w : List ι) : A := (w.map x).prod

def wordSpace {ι : Type*} (x : ι → A) (n : ℕ) : Submodule K A :=
  Submodule.span K {a | ∃ w : List ι, w.length ≤ n ∧ a = wordValue x w}

end SynchronousBinary.FourWordSpan
