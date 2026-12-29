import SynchronousBinary.Tsirelson.Definitions
import SynchronousBinary.SynchronousTracialCharacterization
import SynchronousBinary.QuantumClosureSynchronousApproximation
import SynchronousBinary.FourProjectionApproximation

/-! §§1–3. From physical models to normal tracial moments and back. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open QuantumCorrelations
variable {n k : ℕ}

theorem proposition_2_1 {ι : Type} [Fintype ι] :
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
    closure (finiteNormalTracialMomentSet ι)=closure {m : Moments ι | MatrixRealizable m} := synchronous_tracial_characterization

theorem Cq_sub_Cqa (n : ℕ) : Cq n ⊆ Cqa n :=
  fun _ hp => ⟨subset_closure hp.1, hp.2⟩

theorem Cqa_sub_Cqc (n : ℕ) : Cqa n ⊆ Cqc n :=
  fun _ hp => ⟨quantum_closure_commuting_realizable hp.1 hp.2, hp.2⟩

theorem binary_finite_iff (m : Moments (Fin n)) :
    binaryTable m ∈ Cq n ↔ m ∈ Dfin n := by
  have h₀ := proposition_2_1 (ι := Fin n)
  constructor
  · exact fun h => h₀.1.1 h
  · intro h
    obtain ⟨p,hp,rfl⟩ := h₀.1.2.2 h
    rwa [h₀.2.2.2.1 p (.inl hp.1) hp.2]

theorem binary_approx_iff (m : Moments (Fin n)) :
    binaryTable m ∈ Cqa n ↔ MatrixApproximable m :=
  ⟨fun h => quantum_closure_matrixApproximable h.1 h.2,
    fun h => ⟨matrixApproximable_mem_quantum_closure h,
      (matrixApproximable_synchronous m h).synchronous⟩⟩

theorem binary_commuting_iff (m : Moments (Fin n)) :
    binaryTable m ∈ Cqc n ↔ m ∈ D n :=
  ⟨fun h => commuting_synchronous_normal_moments h.1 h.2,
    fun h => ⟨(normal_moments_commuting_table h).1,
      (normal_moments_commuting_table h).2.synchronous⟩⟩

theorem E_iff_eq (n : ℕ) : E n ↔ Cqa n = Cqc n := by
  constructor
  · intro h
    refine Set.Subset.antisymm (Cqa_sub_Cqc n) ?_
    intro p hp
    have hm := (binary_approx_iff _).mpr (h _ (commuting_synchronous_normal_moments hp.1 hp.2))
    rwa [(proposition_2_1 (ι := Fin n)).2.2.2.1 p (.inr (.inr hp.1)) hp.2] at hm
  · intro h m hm
    rw [← binary_approx_iff, h, binary_commuting_iff]
    exact hm

theorem exact_iff_eq (n : ℕ) : Exact n ↔ Cq n = Cqc n := by
  constructor
  · intro h
    refine Set.Subset.antisymm ((Cq_sub_Cqa n).trans (Cqa_sub_Cqc n)) ?_
    intro p hp
    have hm := (binary_finite_iff _).mpr (h (commuting_synchronous_normal_moments hp.1 hp.2))
    rwa [(proposition_2_1 (ι := Fin n)).2.2.2.1 p (.inr (.inr hp.1)) hp.2] at hm
  · intro h m hm
    rw [← binary_finite_iff, h, binary_commuting_iff]
    exact hm

theorem E_iff_density (n : ℕ) : E n ↔ closure (Dfin n) = D n := by
  have hp := proposition_2_1 (ι := Fin n)
  have hc := hp.2.2.2.2.2.2.2.2.2.2
  constructor
  · intro h
    refine Set.Subset.antisymm (closure_minimal ?_ hp.2.2.2.2.2.2.2.2.2.1.isClosed) ?_
    · exact fun _ ⟨r,_⟩ => ⟨r⟩
    · rw [hc]
      exact fun m hm => (matrixApproximable_iff_mem_closure m).mp (h m hm)
  · intro h m hm
    rw [matrixApproximable_iff_mem_closure, ← hc, h]
    exact hm

theorem E_four : E 4 := by
  rintro m ⟨r⟩
  obtain ⟨A,hA,hO,hS,τ,P,h1,htr,hP,he,_⟩ := normal_model_cstar_moments r
  rw [show m = fun i j => (τ (P i * P j)).re from funext fun i => funext (he i)]
  exact four_projection_matrixApproximable τ h1 htr P hP

theorem lemma_3_1 : closure (Dfin 4) = D 4 := (E_iff_density 4).mp E_four

end SynchronousBinary.Tsirelson
