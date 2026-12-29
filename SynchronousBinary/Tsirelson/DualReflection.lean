import SynchronousBinary.Tsirelson.DualUnits
import Mathlib.Tactic.Module

/-! §16.1. Apply the projection transfer to an arbitrary quadruple
of symmetries in the amplified algebra. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open Response Filter


variable {V : Type*} [CStarAlgebra V]

def Symmetries (S : Fin 4 → V) : Prop :=
  ∀ i, IsSelfAdjoint (S i) ∧ S i * S i = 1

def objective (K : Moments (Fin 4)) (θ : V → ℂ) (S : Fin 4 → V) : ℝ :=
  (∑ i, ∑ j, K i j * (θ (S i * S j)).re) / 2

theorem symmetry_sum {S : Fin 4 → V} (hs : Symmetries S) :
    IsSelfAdjoint (∑ i, S i) := by
  simp only [IsSelfAdjoint, star_sum,(hs _).1.star_eq]

def positiveProjection (s : V) := (1/2:ℝ) • ((1:V)+s)

theorem positive_projection {s : V} (hs : IsSelfAdjoint s) (h : s*s = 1) :
    IsStarProjection (positiveProjection s) := by
  constructor
  · change positiveProjection s * positiveProjection s = positiveProjection s
    simp only [positiveProjection, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
      one_mul, mul_one,h]
    module
  · simp only [IsSelfAdjoint, positiveProjection, star_smul,star_trivial,star_add,star_one,
      hs.star_eq]

theorem reflection_positive (s : V) :
    positiveProjection s + positiveProjection s - 1 = s := by
  unfold positiveProjection
  module

theorem competitor (K : Moments (Fin 4)) (hK : Band.ReflectionTransfer K)
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (N : VonNeumannAlgebra G) (θ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hθ : θ 1 = 1) (cyc : ∀ a b, θ (a*b) = θ (b*a))
    (faith : ∀ a, θ (star a*a) = 0 → a = 0)
    (hn : VonNeumannProjection.NormalOnPositive N θ)
    (hfin : ∀ a : N.toStarSubalgebra, star a*a = 1 → a*star a = 1)
    {S : Fin 4 → N.toStarSubalgebra} (hs : Symmetries S) :
    ∃ w ∈ Band.matrixLimits, (∀ k : ℕ, (w.2.trace ((∑ i, Band.reflection w i)^k)).re =
      (θ ((∑ i, S i)^k)).re) ∧
      objective K w.2.trace (Band.reflection w) ≤ objective K θ S := by
  let P (i) := positiveProjection (S i)
  let m : Moments (Fin 4) := fun i j => (θ (P i * P j)).re
  let z : Band.System := ⟨m,{
    Hilbert := G
    algebra := N
    trace := θ
    normalized := hθ
    cyclic := cyc
    faithful := faith
    normal := hn
    finite := hfin
    projections := P
    isProjection := fun i => positive_projection (hs i).1 (hs i).2
    moments := fun _ _ => rfl
  }⟩
  obtain ⟨w,hw,_,hl,he⟩ := hK z
  have href : Band.reflection z = S := funext fun i => reflection_positive (S i)
  unfold Band.reflectionCost at he
  rw [href] at he hl
  exact ⟨w,hw,hl,he⟩

end SynchronousBinary.Tsirelson.Dual.Clusters
