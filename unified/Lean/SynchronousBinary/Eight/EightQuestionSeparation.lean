import SynchronousBinary.Shared.Projections.NonapproximableProjectionGap
import SynchronousBinary.Eight.EightProjectionCompression
import SynchronousBinary.Four.Approximation.FourQuestionQuantumEquality
import SynchronousBinary.Shared.Correlations.QuantumClosureSynchronousApproximation
import SynchronousBinary.Shared.Traces.NormalCommutingMomentCorrespondence

/-! The unconditional eight-question separation and the introduction's
four/eight theorem, using actual binary quantum correlation sets. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary
open MatrixSpectral HilbertMatrix
open scoped ComplexOrder

theorem exists_eight_nonapproximable_normal_moments :
    ∃ m : Moments (Fin 8), Nonempty (NormalTracialRealization m) ∧ ¬MatrixApproximable m := by
  obtain ⟨h, hh, m, ⟨r⟩, hn⟩ := exists_nonapproximable_finite_normal_family
  have hnr : ¬MatrixApproximable (fun i j => (r.trace (r.projections i * r.projections j)).re) := by
    simpa only [← r.moments] using hn
  obtain ⟨k, hk, X, hX, hnX⟩ := eight_projection_compression hh r.algebra r.trace
    r.normalized r.cyclic r.projections r.isProjection hnr
  let Φ := amplificationEquiv (I := Fin (2 * k)) r.algebra
  let U := representedTrace Φ r.trace
  have hU := representedTrace_properties Φ r.trace r.normalized r.cyclic
  let σ : (amplification (I := Fin (2 * k)) r.algebra).toStarSubalgebra →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀ ((1 / (2 * k : ℂ)) • U.toLinearMap) (by
      intro a ha
      change 0 ≤ (1 / (2 * k : ℂ)) * U a
      exact mul_nonneg (by positivity) (U.map_nonneg ha))
  have hσ : σ 1 = 1 := by
    change 1 / (2 * k : ℂ) * U 1 = 1
    rw [hU.1, Fintype.card_fin]
    have hc : (2 * k : ℂ) ≠ 0 := by exact_mod_cast (Nat.mul_pos (by decide : 0 < 2) hk).ne'
    push_cast
    field_simp
  have htr : ∀ a b, σ (a * b) = σ (b * a) := by
    intro a b
    exact congrArg (fun z : ℂ => 1 / (2 * k : ℂ) * z) (hU.2 a b)
  let Y (i : Fin 8) := Φ (X i)
  have hY (i : Fin 8) : IsStarProjection (Y i) := (hX i).map Φ
  have he (i j : Fin 8) : σ (Y i * Y j) =
      1 / (2 * k : ℂ) * (∑ a, r.trace ((X i * X j) a a)) := by
    change 1 / (2 * k : ℂ) * U (Φ (X i) * Φ (X j)) = _
    rw [← map_mul, representedTrace_map]
  obtain ⟨r8, _⟩ := cstar_normal_tracial_realization σ hσ htr Y hY
  refine ⟨_, ⟨r8⟩, ?_⟩
  simpa only [he] using hnX

namespace QuantumCorrelations

theorem exists_eight_synchronous_separation :
    ∃ p : Table (Fin 8), CommutingRealizable p ∧ SynchronousTable p ∧
      p ∉ closure {q : Table (Fin 8) | FiniteTensorRealizable q} := by
  obtain ⟨m, hm, hn⟩ := exists_eight_nonapproximable_normal_moments
  have hp := normal_moments_commuting_table hm
  refine ⟨binaryTable m, hp.1, hp.2, ?_⟩
  intro ha
  exact hn (quantum_closure_matrixApproximable ha hp.2.synchronous)

theorem eight_question_synchronous_quantum_strict_subset :
    {p : Table (Fin 8) | p ∈ closure {q : Table (Fin 8) | FiniteTensorRealizable q} ∧ SynchronousTable p} ⊂
      {p : Table (Fin 8) | CommutingRealizable p ∧ SynchronousTable p} := by
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · rintro p ⟨hp, hs⟩
    exact ⟨quantum_closure_commuting_realizable hp hs.synchronous, hs⟩
  · intro he
    obtain ⟨p, hp, hs, hn⟩ := exists_eight_synchronous_separation
    have hmem : p ∈ {p : Table (Fin 8) |
        p ∈ closure {q : Table (Fin 8) | FiniteTensorRealizable q} ∧ SynchronousTable p} := by
      rw [he]
      exact ⟨hp, hs⟩
    exact hn hmem.1

theorem four_eight_main :
    ({p : Table (Fin 4) | p ∈ closure {q : Table (Fin 4) | FiniteTensorRealizable q} ∧ SynchronousTable p} =
      {p : Table (Fin 4) | CommutingRealizable p ∧ SynchronousTable p}) ∧
    ({p : Table (Fin 8) | p ∈ closure {q : Table (Fin 8) | FiniteTensorRealizable q} ∧ SynchronousTable p} ⊂
      {p : Table (Fin 8) | CommutingRealizable p ∧ SynchronousTable p}) :=
  ⟨four_question_synchronous_quantum_eq_commuting, eight_question_synchronous_quantum_strict_subset⟩

end QuantumCorrelations
end SynchronousBinary
