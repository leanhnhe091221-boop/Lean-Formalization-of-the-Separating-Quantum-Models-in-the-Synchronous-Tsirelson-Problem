import SynchronousBinary.Tsirelson.Definitions
import SynchronousBinary.CompletedSpatialTensor

/-! The full (not necessarily synchronous) binary models in §7 of the v3 manuscript.
The question type is common to both players but the two lists of operators are independent.
All four models use the same probability table, with `true` denoting answer 1. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Binary
open GrowthAnalysis QuantumCorrelations CommutingStrategy
open scoped TensorProduct
variable {ι : Type}

abbrev Joint (H K : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] := CompletedTensor (H := H) (K := K)

section
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def spatialTable (E : ι → H →L[ℂ] H) (F : ι → K →L[ℂ] K) (ξ : Joint H K) : Table ι :=
  fun i j a b => (inner ℂ ξ (completedSpatial (outcome (E i) a) (outcome (F j) b) ξ)).re

end

def SpatialRealizable (p : Table ι) : Prop :=
  ∃ (H K : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (E : ι → H →L[ℂ] H) (F : ι → K →L[ℂ] K) (ξ : Joint H K),
    (∀ i, IsStarProjection (E i)) ∧ (∀ j, IsStarProjection (F j)) ∧
      ‖ξ‖ = 1 ∧ spatialTable E F ξ = p

def Q (ι : Type) : Set (Table ι) := {p | FiniteTensorRealizable p}
def Qs (ι : Type) : Set (Table ι) := {p | SpatialRealizable p}
def Qa (ι : Type) : Set (Table ι) := closure (Q ι)
def Qc (ι : Type) : Set (Table ι) := {p | CommutingRealizable p}

def alice (p : Table ι) (i j : ι) := p i j true false + p i j true true
def bob (p : Table ι) (i j : ι) := p i j false true + p i j true true
def disagree (p : Table ι) (i : ι) := p i i true false + p i i false true

/-- Coordinatewise bounds for the two 1-marginals and the joint 11 outcome.
Keeping both question labels makes the definition independent of no-signalling. -/
def Close (ε : ℝ) (p q : Table ι) : Prop :=
  ∀ i j, |alice p i j - alice q i j| ≤ ε ∧ |bob p i j - bob q i j| ≤ ε ∧
    |p i j true true - q i j true true| ≤ ε

variable {k : ℕ}
abbrev u (k : ℕ) : Fin (k+2) := (Fin.last k).castSucc
abbrev v (k : ℕ) : Fin (k+2) := Fin.last (k+1)
abbrev aList (i : Fin (k+1)) : Fin (k+2) := i.castSucc
def bList (i : Fin (k+1)) : Fin (k+2) := if i = Fin.last k then v k else i.castSucc

def splitTable (q : Table (Fin (k+2))) : Table (Fin (k+1)) :=
  fun i j => q (aList i) (bList j)

/-- The auxiliary Gram error and the bound in (7.3), with the constant term counted once. -/
def gramError (ε : ℝ) := ε + 2 * Real.sqrt ε

def recoveryError (c₀ : ℝ) (c : Fin (k+2) → ℝ) (ε : ℝ) :=
  gramError ε + 2 * (|c₀| + ∑ i, |c i|) *
    (|c (u k)|⁻¹ + |c (v k)|⁻¹) * Real.sqrt (gramError ε)

def ExtensionBound (q : Table (Fin (k+2))) (c₀ : ℝ) (c : Fin (k+2) → ℝ) : Prop :=
  ∀ {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (E : Fin (k+1) → H →L[ℂ] H) (F : Fin (k+1) → K →L[ℂ] K) (ξ : Joint H K),
    (∀ i, IsStarProjection (E i)) → (∀ i, IsStarProjection (F i)) → ‖ξ‖ = 1 →
    ∀ ε : ℝ, 0 ≤ ε → Close ε (spatialTable E F ξ) (splitTable q) →
    ∃ (A : Fin (k+2) → H →L[ℂ] H) (B : Fin (k+2) → K →L[ℂ] K),
      (∀ i, IsStarProjection (A i)) ∧ (∀ i, IsStarProjection (B i)) ∧
      (∀ i, A (aList i) = E i) ∧ (∀ i, B (bList i) = F i) ∧
      Close (recoveryError c₀ c ε) (spatialTable A B ξ) q

def ThreeSynchronous (p : Table (Fin 4)) : Prop :=
  (∀ i : Fin 3, disagree p i.castSucc = 0) ∧ 0 < disagree p 3

abbrev Rule (ι : Type) := ι → ι → Bool → Bool → ℚ

def Valid (g : Rule ι) : Prop := ∀ i j a b, 0 ≤ g i j a b ∧ g i j a b ≤ 1

def SynchronousRule (g : Rule ι) : Prop :=
  (∀ i a b, g i i a b = if a = b then 1 else 0) ∧
  (∀ i j a b, g i j a b = g j i b a) ∧
  (∀ i j, i ≠ j → ∀ a b, 0 < g i j a b ∧ g i j a b < 1)

variable [Fintype ι]
/-- Bell score in the full probability coordinates. -/
def score (g : Rule ι) (p : Table ι) : ℝ :=
  ∑ i, ∑ j, ∑ a, ∑ b, (g i j a b : ℝ) * p i j a b

/-- Uniform independent questions. The coefficient of every probability is rational. -/
def win (g : Rule ι) (p : Table ι) : ℝ :=
  score g p / (Fintype.card ι : ℝ)^2

def value (g : Rule ι) (S : Set (Table ι)) : ℝ := sSup (win g '' S)

def GameGap (g : Rule ι) : Prop :=
  value g (Q ι) = value g (Qa ι) ∧ value g (Qa ι) < value g (Qc ι) ∧ value g (Qc ι) < 1

end SynchronousBinary.Tsirelson.Binary
