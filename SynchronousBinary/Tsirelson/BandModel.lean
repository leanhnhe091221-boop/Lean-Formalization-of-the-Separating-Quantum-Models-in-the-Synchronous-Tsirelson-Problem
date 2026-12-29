import SynchronousBinary.Tsirelson.BandSelector
import SynchronousBinary.Tsirelson.BandBessel

noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology

def amplitude (r : ℝ) := Real.sqrt (4 - (4*r)^2)

def model (L r α ω : ℝ) (x : ℤ → ℝ) (i : ℤ) :=
  ((1 - 2*r*L) * ((i:ℝ)+1/2 - α) - ω) * x i +
    ((if r = 0 then (1/2) * (amplitude r * x (-1-i)) + (5/4) * (amplitude r * x (1-i)) else 0) -
    5/16 / 2 * (amplitude r * (amplitude r * x (i+2)) + amplitude r * (amplitude r * x (i-2))))

structure Target (L r α ω : ℝ) (u : ℤ → ℝ) : Prop where
  unit : HasSum (fun i => u i ^ 2) 1
  simple : ∀ y : ℤ → ℝ, Summable (fun i => y i ^ 2) →
    (∀ i, model L r α ω y i = 0) → ∃ c : ℝ, ∀ i, y i = c*u i
  blocked : ∀ (y : ℤ → ℝ) (j : ℤ), Summable (fun i => y i ^ 2) →
    (∀ i, model L r α ω y i = if j=i then 1 else 0) → u j = 0
  exclude : ∀ y : ℤ → ℝ, Summable (fun i => y i ^ 2) →
    (∀ i, model L (1/L-r) (1/4-α) ω y i = 0) → ∀ i, y i = 0

end SynchronousBinary.Tsirelson.Band

