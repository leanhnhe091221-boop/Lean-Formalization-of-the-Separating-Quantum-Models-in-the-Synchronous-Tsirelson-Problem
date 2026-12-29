import SynchronousBinary.Tsirelson.RestrictedDefinitions
import SynchronousBinary.Tsirelson.Definitions
import SynchronousBinary.FactorDefinitions
import SynchronousBinary.MatrixUltratrace

/-! Independent statement vocabulary for §5 of the December 29 manuscript.
The right side ranges over every free ultrafilter on ℕ and every sequence
of nonzero full matrix sizes. There is no approximation assumption outside
the positive-weight affine locus. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Five
open Restricted Filter MatrixAnalysis
open scoped ComplexOrder CStarAlgebra

abbrev Source := Space.{0} → Prop

/-- A normalized cyclic positive trace is already part of `Space`. -/
def Normal (X : Space.{0}) : Prop :=
  (∀ x, X.tr (star x*x) = 0 → x = 0) ∧ VonNeumannProjection.NormalOnPositive X.M X.tr

def allTracial : Source := fun _ => True

/-- Exactly the two choices of the source class from §4. -/
def Allowed (S : Source) : Prop := S = allTracial ∨
  ∃ F : Space.{0}, Normal F ∧ VonNeumannFactor.IsFactor F.M ∧ S = InClass F

def matrixProducts : Source := fun X =>
  ∃ (d : ℕ → ℕ) (hd : ∀ i, 0 < d i) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧
    ∃ f : MatrixTracialQuotient d (U : Filter ℕ) ≃⋆ₐ[ℂ] X.Alg,
      ∀ x, X.tr (f x) = matrixUltratrace d hd U x

/-- The fifth projection has positive slope t on the right. The scalar σ
may have either sign. -/
def Tests (S : Source) : Prop :=
  ∀ X : Space.{0}, S X → Normal X → ∀ R : Fin 5 → X.Alg,
    (∀ i, IsStarProjection (R i)) → ∀ (w : Fin 4 → ℝ) (σ t : ℝ),
    (∀ i, 0 < w i) → 0 < t →
    (∑ i, w i • ((2:ℝ) • R i.castSucc - 1)) = σ • (1 : X.Alg) + t • R 4 →
    MatrixApproximable (fun i j => (X.tr (R i * R j)).re)

/-- H(x)ᵀ W H(y) with W = [[A,B],[B,D]]. -/
def form (A B D x y : ℝ) : ℝ := A*x*y + B*(x*y^2+x^2*y) + D*x^2*y^2

/-- The original four sites have indices 0,...,3. The two other sites are
g and d (the diamond). -/
def coeff (A B D : ℝ) (x : Fin 4 → ℝ) (g d : ℝ) : Moments (Fin 4) :=
  fun i j => form A B D (x i) (x j) - form A B D g d

def slope (A B D : ℝ) (x : Fin 4 → ℝ) (g d : ℝ) (i : Fin 4) : ℝ :=
  form A B D (x i) d - form A B D g d

/-- c = tₕ − 2tₚ. The index in the manuscript is k.val + 1. -/
def thresholds (n : ℕ) (a b L c : ℝ) (k : Fin n) : ℝ :=
  1 + b/a + L * (k.val+1:ℝ) + c/a * ((k.val+1:ℝ)*k.val/2)

/-- Formula (5.2) evaluated with normalized trace. -/
def objective {n : ℕ} (C : Moments (Fin 4)) (b : Fin 4 → ℝ) (a : ℝ)
    (y : Fin n → ℝ) (X : Space.{0}) (P : Fin 4 → X.Alg) : ℝ :=
  (∑ j, ∑ i ∈ Finset.Iio j, C i j * (X.tr (P i * P j)).re) +
    (∑ i, b i * (X.tr (P i)).re) -
    a * ∑ k, (X.tr ((∑ i, P i) - y k • (1 : X.Alg))⁺).re

def values {n : ℕ} (S : Source) (C : Moments (Fin 4)) (b : Fin 4 → ℝ)
    (a : ℝ) (y : Fin n → ℝ) : Set ℝ :=
  {z | ∃ X : Space.{0}, S X ∧ Normal X ∧ ∃ P : Fin 4 → X.Alg,
    (∀ i, IsStarProjection (P i)) ∧ objective C b a y X P = z}

end SynchronousBinary.Tsirelson.Five
