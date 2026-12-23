import SynchronousBinary.Shared.Traces.NormalCommutingMomentCorrespondence
import SynchronousBinary.Shared.Traces.FiniteTracialMomentConvexity

/-! Proposition prop:moments: all three affine moment bijections, their common
inverse, convexity, compactness, and the normalized full-matrix closure statement. -/
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
variable {ι : Type} [Fintype ι]

theorem synchronous_tracial_characterization :
    Set.BijOn (@tableMoments ι)
      {p : Table ι | FiniteTensorRealizable p ∧ ∀ i a b, a≠b → p i i a b=0}
      (finiteNormalTracialMomentSet ι) ∧
    Set.BijOn (@tableMoments ι)
      {p : Table ι | p∈closure {q : Table ι | FiniteTensorRealizable q} ∧ ∀ i a b, a≠b → p i i a b=0}
      (closure (finiteNormalTracialMomentSet ι)) ∧
    Set.BijOn (@tableMoments ι)
      {p : Table ι | CommutingRealizable p ∧ ∀ i a b, a≠b → p i i a b=0}
      (normalTracialMomentSet ι) ∧
    (∀ p : Table ι,
      (FiniteTensorRealizable p ∨ p∈closure {q : Table ι | FiniteTensorRealizable q} ∨ CommutingRealizable p) →
      (∀ i a b, a≠b → p i i a b=0) → binaryTable (tableMoments p)=p) ∧
    (∀ m : Moments ι, tableMoments (binaryTable m)=m) ∧
    (∀ (p q : Table ι) (t : ℝ), tableMoments (t • p+(1-t) • q)=
      t • tableMoments p+(1-t) • tableMoments q) ∧
    (∀ (m n : Moments ι) (t : ℝ), binaryTable (t • m+(1-t) • n)=
      t • binaryTable m+(1-t) • binaryTable n) ∧
    Convex ℝ (finiteNormalTracialMomentSet ι) ∧ Convex ℝ (normalTracialMomentSet ι) ∧
    IsCompact (normalTracialMomentSet ι) ∧
    closure (finiteNormalTracialMomentSet ι)=closure {m : Moments ι | MatrixRealizable m} := by
  rw [finite_normal_tracial_moment_set_eq]
  have hq : {p : Table ι | FiniteTensorRealizable p ∧ ∀ i a b, a≠b → p i i a b=0}=
      {p : Table ι | FiniteTensorRealizable p ∧ SynchronousTable p} := by
    ext p
    exact and_congr_right fun hp => (physical_synchrony_iff p (Or.inl hp)).symm
  have hqa : {p : Table ι | p∈closure {q : Table ι | FiniteTensorRealizable q} ∧
      ∀ i a b, a≠b → p i i a b=0}=
      {p : Table ι | p∈closure {q : Table ι | FiniteTensorRealizable q} ∧ SynchronousTable p} := by
    ext p
    exact and_congr_right fun hp => (physical_synchrony_iff p (Or.inr (Or.inl hp))).symm
  have hqc : {p : Table ι | CommutingRealizable p ∧ ∀ i a b, a≠b → p i i a b=0}=
      {p : Table ι | CommutingRealizable p ∧ SynchronousTable p} := by
    ext p
    exact and_congr_right fun hp => (physical_synchrony_iff p (Or.inr (Or.inr hp))).symm
  rw [hq,hqa,hqc]
  exact ⟨finite_synchronous_moment_bijection,synchronous_quantum_closure_finite_tracial_bijection,
    commuting_normal_moment_bijection,
    (fun p hp hs => binaryTable_reconstruct p ((physical_synchrony_iff p hp).mpr hs)),(fun _ => rfl),
    finite_synchronous_moment_affine_bijection.2.1,finite_synchronous_moment_affine_bijection.2.2,
    finiteTracialRealizable_convex,normal_tracial_moments_compact_convex.2,
    normal_tracial_moments_compact_convex.1,finite_tracial_closure_eq_matrix_closure⟩

end SynchronousBinary.QuantumCorrelations
