import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring

/-! Coordinate form of the two-sided operator (14.2). -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band

def zeta (i : ℤ) := 1/2 - (if i % 2 = 0 then (i:ℝ) else -(i:ℝ))

def edge (i : ℤ) := if i%2 = 0 then (5:ℝ)/2 else 1

def infinite (u : ℤ → ℝ) (i : ℤ) :=
  zeta i * u i + edge (i-1)*u (i-1) + edge i * u (i+1) -
  5/8*(u (i-2) + u (i+2))

structure SimpleMode (ω : ℝ) (u : ℤ → ℝ) : Prop where
  unit : HasSum (fun i => u i ^ 2) 1
  eigen : ∀ i, infinite u i = ω * u i
  simple : ∀ v : ℤ → ℝ, Summable (fun i => v i ^ 2) →
    (∀ i, infinite v i = ω * v i) → ∃ c : ℝ, ∀ i, v i = c * u i
  isolated : ∀ n : ℤ, ω ≠ (n:ℝ)-1/4

theorem infinite_formula (u : ℤ → ℝ) (i : ℤ) :
    infinite u i =
      (1/2 + if i % 2 = 0 then -(i : ℝ) else i) * u i +
      (if i%2 = 0 then 1 else 5/2 : ℝ) * u (i-1) +
      (if i%2 = 0 then 5/2 else 1 : ℝ) * u (i+1) -
      (5/8 : ℝ) * (u (i-2) + u (i+2)) := by
  by_cases e : i%2 = 0
  · simp only [infinite,zeta,edge,e,if_true,if_false,show (i-1)%2 ≠ 0 by omega]
    <;> ring
  · simp only [infinite,zeta,edge,e,if_true,if_false,show (i-1)%2 = 0 by omega]
    <;> ring

end SynchronousBinary.Tsirelson.Band
