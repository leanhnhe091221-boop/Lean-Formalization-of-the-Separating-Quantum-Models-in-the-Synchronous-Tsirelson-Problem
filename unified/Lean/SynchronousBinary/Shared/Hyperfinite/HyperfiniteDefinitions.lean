import SynchronousBinary.Shared.Hyperfinite.HyperfiniteVonNeumann
import SynchronousBinary.Shared.Traces.TracialUltratraceDefinitions

/-! A fixed concrete factorial-tower model and its actual bounded-sequence
tracial ultrapower. The hyperfilter is chosen by Mathlib, without an extra axiom. -/
noncomputable section
namespace SynchronousBinary.Hyperfinite
open Filter
open scoped ComplexOrder

abbrev H := HyperfiniteConstruction.TowerHilbert (hyperfilter ℕ)

def R : VonNeumannAlgebra H :=
  HyperfiniteConstruction.towerVonNeumann (hyperfilter ℕ) Nat.hyperfilter_le_atTop

def trace : R.toStarSubalgebra →ₚ[ℂ] ℂ :=
  HyperfiniteConstruction.towerTrace (hyperfilter ℕ) Nat.hyperfilter_le_atTop

theorem trace_one : trace 1=1 :=
  HyperfiniteConstruction.towerTrace_one (hyperfilter ℕ) Nat.hyperfilter_le_atTop

theorem trace_cyclic (a b : R.toStarSubalgebra) : trace (a*b)=trace (b*a) :=
  HyperfiniteConstruction.towerTrace_cyclic (hyperfilter ℕ) Nat.hyperfilter_le_atTop a b

def stageMap (n : ℕ) : HyperfiniteConstruction.StageMatrix n →⋆ₐ[ℂ] R.toStarSubalgebra :=
  HyperfiniteConstruction.intoTower (hyperfilter ℕ) Nat.hyperfilter_le_atTop n

abbrev Ultrapower := TracialUltrapower.TraceQuotient trace trace_cyclic (hyperfilter ℕ : Filter ℕ)

def ultrapowerTrace : Ultrapower → ℂ :=
  TracialUltrapower.ultratrace trace trace_cyclic trace_one (hyperfilter ℕ)

def diagonal : R.toStarSubalgebra →⋆ₐ[ℂ] Ultrapower :=
  TracialUltrapower.diagonal trace trace_cyclic (hyperfilter ℕ)

end SynchronousBinary.Hyperfinite
