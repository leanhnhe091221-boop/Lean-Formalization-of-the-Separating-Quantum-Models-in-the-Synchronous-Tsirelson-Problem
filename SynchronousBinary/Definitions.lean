import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! Definitions for the numerical part of Section 2. Admissibility is only
positivity of the reconstructed table; it is NOT quantum realizability. -/
noncomputable section
namespace SynchronousBinary

abbrev Moments (ι : Type*) := ι → ι → ℝ
abbrev Table (ι : Type*) := ι → ι → Bool → Bool → ℝ

def binaryTable {ι : Type*} (m : Moments ι) : Table ι := fun i j a b =>
  match a, b with
  | true, true => m i j
  | true, false => m i i - m i j
  | false, true => m j j - m i j
  | false, false => 1 - m i i - m j j + m i j

def tableMoments {ι : Type*} (p : Table ι) : Moments ι :=
  fun i j => p i j true true

def Admissible {ι : Type*} (m : Moments ι) : Prop :=
  (∀ i j, m i j = m j i) ∧
  (∀ i j, 0 ≤ m i j) ∧
  (∀ i j, m i j ≤ m i i) ∧
  (∀ i j, m i i + m j j - 1 ≤ m i j)

structure SynchronousTable {ι : Type*} (p : Table ι) : Prop where
  nonneg : ∀ i j a b, 0 ≤ p i j a b
  normalized : ∀ i j, p i j false false + p i j false true +
    p i j true false + p i j true true = 1
  synchronous : ∀ i a b, a ≠ b → p i i a b = 0
  alice : ∀ i j a, p i j a false + p i j a true =
    p i i a false + p i i a true
  bob : ∀ i j b, p i j false b + p i j true b =
    p j j false b + p j j true b
  exchange : ∀ i j a b, p i j a b = p j i b a

def IsMatrixProjection {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  P * P = P ∧ P.conjTranspose = P

def matrixMoments {ι : Type*} {d : ℕ}
    (P : ι → Matrix (Fin d) (Fin d) ℂ) : Moments ι :=
  fun i j => (Matrix.trace (P i * P j)).re / d

/-- Moments from a single nonzero full matrix algebra with normalized trace. -/
def MatrixRealizable {ι : Type*} (m : Moments ι) : Prop :=
  ∃ (d : ℕ), 0 < d ∧ ∃ P : ι → Matrix (Fin d) (Fin d) ℂ,
    (∀ i, IsMatrixProjection (P i)) ∧ m = matrixMoments P

/-- Exactly the entrywise approximation requested in Theorem 3.1.
This definition makes no assertion that any particular tuple is approximable. -/
def MatrixApproximable {ι : Type*} (m : Moments ι) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m' : Moments ι,
    MatrixRealizable m' ∧ ∀ i j, |m i j - m' i j| < ε

end SynchronousBinary
