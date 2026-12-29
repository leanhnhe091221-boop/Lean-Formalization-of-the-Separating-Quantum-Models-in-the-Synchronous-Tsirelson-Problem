import SynchronousBinary.Tsirelson.DualCharts

/-! The real physical second variation in an eigenbasis of the multiplier. -/
noncomputable section

namespace SynchronousBinary.Tsirelson.Dual.Clusters
open AppendixB
abbrev Mat5 := Matrix (Fin 5) (Fin 5) ℝ

def chartResidual (K : Moments (Fin 4)) (s : Fin 4 → Mat5) (L : Mat5) (i : Fin 4) :=
  (∑ j, K i j • s j) - L

def hessian (K : Moments (Fin 4)) (s : Fin 4 → Mat5) (L : Mat5)
    (v w : Fin 4 → Mat5) : ℝ :=
  (∑ i, ∑ j, K i j * (v i * w j).trace) -
    ∑ i, (chartResidual K s L i * s i * (v i * w i)).trace

def entryVelocity (v : Fin 4 → Mat5 →ₗ[ℝ] Mat5) (a : Fin 5 × Fin 5) (i : Fin 4) : Mat5 :=
  v i (Matrix.single a.1 a.2 1)

def chartForm (K : Moments (Fin 4)) (s : Fin 4 → Mat5) (L : Mat5)
    (v : Fin 4 → Mat5 →ₗ[ℝ] Mat5) : EntryForm := fun a b =>
  (hessian K s L (entryVelocity v a) (entryVelocity v b) +
    hessian K s L (entryVelocity v b) (entryVelocity v a)) / 2

end SynchronousBinary.Tsirelson.Dual.Clusters
