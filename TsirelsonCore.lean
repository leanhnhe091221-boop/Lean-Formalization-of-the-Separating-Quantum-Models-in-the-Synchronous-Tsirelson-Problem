import SynchronousBinary.Tsirelson.BinaryModels
import SynchronousBinary.Tsirelson.FiveDefinitions
import Mathlib.Algebra.Polynomial.AlgebraMap
import SynchronousBinary.VonNeumannCStarOrder
import SynchronousBinary.Tsirelson.Definitions
import SynchronousBinary.MatrixUltratrace
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Real.Sqrt

/-! Definitions for the independent main challenge. -/
noncomputable section
open Filter SynchronousBinary SynchronousBinary.Tsirelson SynchronousBinary.MatrixAnalysis
namespace TsirelsonCore

def Dichotomy : Prop :=
  (∀ n : ℕ, 1 ≤ n → n ≤ 4 → Cq n = Cqa n ∧ Cqa n = Cqc n) ∧
  (∀ n : ℕ, 5 ≤ n → Cq n ⊂ Cqa n ∧ Cqa n ⊂ Cqc n)

def fixedSizeMoments (ι : Type*) (d : ℕ) : Set (Moments ι) :=
  {M | ∃ P : ι → Matrix (Fin d) (Fin d) ℂ,
    (∀ i, IsMatrixProjection (P i)) ∧ M = matrixMoments P}

def extremeMarginals : Set (Fin 4 → ℝ) :=
  (fun M : Moments (Fin 4) => fun i => M i i) '' (D 4).extremePoints ℝ

def MarginalPattern (t : Fin 4 → ℝ) (d : ℕ) : Prop :=
  (Odd d ∧ ∀ i, t i = 1/2 + 1/(2*d) ∨ t i = 1/2 - 1/(2*d)) ∨
  (Even d ∧ 2 ≤ d ∧ ∃ j, (t j = 1/2 + 1/d ∨ t j = 1/2 - 1/d) ∧
    ∀ i, i ≠ j → t i = 1/2)

def ThreeLines {ι : Type*} (x y : ι → ℝ) : Prop :=
  ∃ i j k, x i * y j - y i * x j ≠ 0 ∧
    x k * y j - y k * x j ≠ 0 ∧ x i * y k - y i * x k ≠ 0

def ConnesEmbeddable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (τ : A → ℂ) : Prop :=
  ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧
    ∃ f : A →⋆ₐ[ℂ] MatrixTracialQuotient d (U : Filter ℕ),
      Function.Injective f ∧ ∀ x, matrixUltratrace d hd U (f x) = τ x

/- Spectral laws are represented by all moments. The set of values in
each model is formed with the same fixed tuple of laws. -/
open scoped ComplexOrder
variable {n : ℕ}

abbrev MQ (d : ℕ → ℕ) := MatrixTracialQuotient d (hyperfilter ℕ : Filter ℕ)
abbrev utrace (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) :=
  matrixUltratraceLinear d hd (hyperfilter ℕ)

def FiniteLaw (l : ℕ → ℝ) : Prop :=
  ∃ (d : ℕ) (p a : Fin d → ℝ),
    (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧ ∀ k : ℕ, l k = ∑ j, p j * (a j)^k

def tracialPairs (L : Fin n → ℕ → ℝ) : Set (Moments (Fin n)) :=
  {m | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
    τ 1 = 1 ∧ (∀ x y, τ (x*y) = τ (y*x)) ∧ (∀ x, τ (star x*x) = 0 → x = 0) ∧
    VonNeumannProjection.NormalOnPositive N τ ∧
    (∀ V, star V * V = (1 : N.toStarSubalgebra) → V * star V = 1) ∧
    ∃ X : Fin n → N.toStarSubalgebra, (∀ i, IsSelfAdjoint (X i)) ∧
      (∀ i k, (τ ((X i)^k)).re = L i k) ∧ ∀ i j, (τ (X i * X j)).re = m i j}

def limitPairs (L : Fin n → ℕ → ℝ) : Set (Moments (Fin n)) :=
  {m | ∃ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (Y : Fin n → MQ d),
    (∀ i, IsSelfAdjoint (Y i)) ∧ (∀ i k, (utrace d hd ((Y i)^k)).re = L i k) ∧
      ∀ i j, (utrace d hd (Y i * Y j)).re = m i j}


def cost [NeZero n] (w : Fin n → ℝ) (m : Moments (Fin n)) := ∑ i, w i * m i (i+1)

def SameInfima [NeZero n] (w : Fin n → ℝ) : Prop :=
  ∀ L : Fin n → ℕ → ℝ, (tracialPairs L).Nonempty →
    sInf (cost w '' tracialPairs L) = sInf (cost w '' limitPairs L)

def FiniteInfimumGap [NeZero n] (w : Fin n → ℝ) : Prop :=
  ∃ L : Fin n → ℕ → ℝ, (∀ i, FiniteLaw (L i)) ∧
    (tracialPairs L).Nonempty ∧ (limitPairs L).Nonempty ∧
    sInf (cost w '' tracialPairs L) < sInf (cost w '' limitPairs L)

open TopologicalSpace
variable {A : Type*} [CStarAlgebra A] [PartialOrder A]

def OrderNormal (φ : A →L[ℂ] ℂ) : Prop :=
  ∀ (s : Set A), s.Nonempty → DirectedOn (· ≤ ·) s → (∀ a ∈ s, 0 ≤ a) →
    ∀ S, IsLUB s S → ∀ ε : ℝ, 0 < ε → ∃ a ∈ s, ∀ b ∈ s, a ≤ b → ‖φ S - φ b‖ < ε

/-- Separability of the space of normal functionals in the dual norm. -/
def SeparablePredual (A : Type*) [CStarAlgebra A] [PartialOrder A] : Prop :=
  SeparableSpace {φ : A →L[ℂ] ℂ // OrderNormal φ}


open SynchronousBinary.QuantumCorrelations
abbrev UpperEntry (ι : Type) [LinearOrder ι] := {ij : ι × ι // ij.1 ≤ ij.2}

variable {ι : Type} [LinearOrder ι] [Fintype ι]

/-- A real linear functional with rational coefficients in the upper triangular entries. -/
def rationalScore (c : UpperEntry ι → ℚ) : Moments ι →L[ℝ] ℝ :=
  ∑ e : UpperEntry ι, (c e : ℝ) •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) e.val.2).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ι → ℝ) e.val.1)

/-- Evaluate a rational polynomial in a possibly noncommutative complex algebra. -/
def spectralEval {A : Type} [Ring A] [Algebra ℂ A] (p : Polynomial ℚ) (x : A) : A :=
  Polynomial.aeval x (p.map (algebraMap ℚ ℂ))

/-- Formula (18.1), evaluated in faithful normal tracial realizations.
The diagonal coefficients in c are the linear terms bᵢ. -/
def tracialSpectralValues (p : Polynomial ℚ) (c : UpperEntry (Fin 4) → ℚ) : Set ℝ :=
  {y | ∃ (m : Moments (Fin 4)) (r : NormalTracialRealization m),
    (r.trace (spectralEval p (∑ i, r.projections i))).re + rationalScore c m = y}

/-- Formula (18.1) in full matrix algebras with normalized trace. -/
def matrixSpectralValues (p : Polynomial ℚ) (c : UpperEntry (Fin 4) → ℚ) : Set ℝ :=
  {y | ∃ (d : ℕ) (_ : 0 < d) (P : Fin 4 → Matrix (Fin d) (Fin d) ℂ),
    (∀ i, IsMatrixProjection (P i)) ∧
    (spectralEval p (∑ i, P i)).trace.re / d + rationalScore c (matrixMoments P) = y}


def PairwiseAmplificationTest {A : Type*} [Ring A] [StarRing A] (τ : A → ℂ) (m : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ P : Fin m → Matrix (Fin k) (Fin k) A,
    (∀ i, IsStarProjection (P i)) → ∀ ε : ℝ, 0 < ε →
      ∃ d : ℕ, 0 < d ∧ ∃ Q : Fin m → Matrix (Fin d) (Fin d) ℂ, (∀ i, IsStarProjection (Q i)) ∧
        ∀ i j, i ≤ j →
          ‖(∑ l, τ ((P i * P j) l l)) / k - Matrix.trace (Q i * Q j) / (d : ℂ)‖ < ε

def RationalSeparation : Prop :=
  ∃ (c : UpperEntry (Fin 5) → ℚ) (δ : ℚ) (m : Moments (Fin 5)), 0 < δ ∧
    m ∈ D 5 ∧ IsMaxOn (rationalScore c) (D 5) m ∧
    sSup (rationalScore c '' {a : Moments (Fin 5) | MatrixRealizable a}) + (δ : ℝ) ≤
      rationalScore c m

end TsirelsonCore
