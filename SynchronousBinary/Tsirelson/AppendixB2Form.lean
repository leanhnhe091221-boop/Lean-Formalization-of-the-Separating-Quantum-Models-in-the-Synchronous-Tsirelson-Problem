import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The polarized central form (15.2). The path term uses maximum-index parity.
The commutator with the diagonal uses its consecutive differences along each parity:
for j = i + 2 the difference is the signed sum of the three intervening masses,
with weight two in the middle. Symmetry of the two bands contributes a factor two. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixB

/-- A matching starts on even sites when b = 0, odd sites when b = 1. -/
def mate (b i : ℤ) : ℤ := if i % 2 = b then i+1 else i-1

/-- The constant 1/2 in ζ cancels in every spectral gap. -/
def zig (i : ℤ) : ℤ := if i % 2 = 0 then -i else i

def rankOne (u : ℤ → ℝ) (i j : ℤ) : ℝ := u i * u j

/-- The quotient on the diagonal is zero. -/
def skewJ (u : ℤ → ℝ) (i j : ℤ) : ℝ := rankOne u i j / ((zig j - zig i : ℤ) : ℝ)

/-- Half of the commutator with T for b = 1, or with R for b = 0. -/
def halfComm (b : ℤ) (u : ℤ → ℝ) (i j : ℤ) : ℝ :=
  skewJ u i (mate b j) - skewJ u (mate b i) j

def pathTerm (u v : ℤ → ℝ) (i j : ℤ) : ℝ :=
  if max i j % 2 = 0 then 0 else u i ^ 2 * v j ^ 2

def skewTerm (u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  skewJ u i (i+2) * (if i % 2 = 0 then -1 else 1) *
    (v i ^ 2 + 2 * v (i+1) ^ 2 + v (i+2) ^ 2)

def tracePair (X Y : ℤ → ℤ → ℝ) : ℝ := ∑' z : ℤ × ℤ, X z.1 z.2 * Y z.2 z.1

def rawForm (u v : ℤ → ℝ) : ℝ :=
  (∑' z : ℤ × ℤ, pathTerm u v z.1 z.2) + (5/8) * (∑' i : ℤ, skewTerm u v i) +
  (1/2) * tracePair (rankOne u) (halfComm 1 v) -
  (5/4) * tracePair (rankOne u) (halfComm 0 v) -
  (5/8) * tracePair (halfComm 1 u) (halfComm 0 v)

def centralForm (u v : ℤ → ℝ) : ℝ := (rawForm u v + rawForm v u) / 2

end SynchronousBinary.Tsirelson.AppendixB
