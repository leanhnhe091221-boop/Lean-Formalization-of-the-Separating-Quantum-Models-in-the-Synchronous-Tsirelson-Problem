import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section
namespace SynchronousBinary.Tsirelson.Permute

variable {ι : Type*}

def linearValue (U : Fin 8 → ℝ) (x : ι → ℝ) (g : Fin 8 → ι) : ℝ :=
  ∑ k, U k * x (g k)

def LinearEq (x m : ι → ℝ) (o : ι) (i j : Fin 8) (U V : Fin 8 → ℝ) : Prop :=
  ∀ g : Fin 8 → ι, Function.Injective g → (∀ k, g k ≠ o) →
    linearValue U x g * (m (g j) + m (g 7)) = linearValue V x g * (m (g i) + m (g 7)) ∧
      linearValue U x g ≠ 0 ∧ linearValue V x g ≠ 0

def TripleEq (x m : Fin 8 → ℝ) (A B C D E F : ℝ) : Prop :=
  ∀ i j h : Fin 8, i ≠ j → i ≠ h → j ≠ h →
    (A*x i + B*x j + C*x h) * (m j + m h) =
      (D*x i + E*x j + F*x h) * (m i + m h) ∧
    A*x i + B*x j + C*x h ≠ 0 ∧ D*x i + E*x j + F*x h ≠ 0

end SynchronousBinary.Tsirelson.Permute
