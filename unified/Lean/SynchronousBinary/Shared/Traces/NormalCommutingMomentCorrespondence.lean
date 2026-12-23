import SynchronousBinary.Shared.Traces.NormalTracialMomentModels
import SynchronousBinary.Shared.Correlations.QuantumClosureCommuting

/-! The actual synchronous commuting-operator tables are in bijection with
the paper's normal finite von Neumann moment set. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open CommutingStrategy TracialWords
open scoped ComplexOrder
variable {ι : Type}

theorem commuting_synchronous_word_model {p : Table ι} (hp : CommutingRealizable p)
    (hs : ∀ i a b, a≠b → p i i a b=0) :
    ∃ f : List ι → ℂ, IsTracialWordState f ∧ p=binaryTable (wordMoments f) := by
  rcases hp with ⟨H,hN,hI,hC,E,F,Ω,hΩ,hE,hF,hc,rfl⟩
  exact ⟨_,(compatibleWordTable_of_strategy E F Ω hΩ hE hF hc).synchronous hs⟩

theorem wordState_synchronous_table (f : List ι → ℂ) (hf : IsTracialWordState f) :
    SynchronousTable (binaryTable (wordMoments f)) := by
  let τ := gnsTrace f hf
  let σ : PositiveTrace (GNSAlgebra f hf) :=
    { toAddHom := {toFun := fun a => (τ a).re
                   map_zero' := by simp
                   map_add' := by intros; simp}
      normalized := by change (gnsTrace f hf 1).re=1; rw [gnsTrace_one]; rfl
      cyclic := fun a b => congrArg Complex.re (gnsTrace_cyclic f hf a b)
      positive := fun a => (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg a))).1 }
  have h := trace_projection_table σ (gnsProjection f hf)
    (fun i => ⟨(gnsProjection_isStarProjection f hf i).isIdempotentElem.eq,
      (gnsProjection_isStarProjection f hf i).isSelfAdjoint.star_eq⟩)
  change SynchronousTable (binaryTable (fun i j => (gnsTrace f hf
    (gnsProjection f hf i*gnsProjection f hf j)).re)) at h
  rwa [gnsTrace_moments] at h

theorem commuting_synchronous_normal_moments {p : Table ι} (hp : CommutingRealizable p)
    (hs : ∀ i a b, a≠b → p i i a b=0) : tableMoments p∈normalTracialMomentSet ι := by
  rw [normal_tracial_moment_set_eq]
  obtain ⟨f,hf,rfl⟩ := commuting_synchronous_word_model hp hs
  exact ⟨f,hf,rfl⟩

theorem normal_moments_commuting_table {m : Moments ι} (hm : m∈normalTracialMomentSet ι) :
    CommutingRealizable (binaryTable m) ∧ SynchronousTable (binaryTable m) := by
  rw [normal_tracial_moment_set_eq] at hm
  rcases hm with ⟨f,hf,rfl⟩
  exact ⟨wordState_commuting_realizable f hf,wordState_synchronous_table f hf⟩

theorem commuting_synchronous_eq_normal_image :
    {p : Table ι | CommutingRealizable p ∧ SynchronousTable p}=
      binaryTable '' normalTracialMomentSet ι := by
  ext p
  constructor
  · rintro ⟨hp,hs⟩
    exact ⟨tableMoments p,commuting_synchronous_normal_moments hp hs.synchronous,
      binaryTable_reconstruct p hs⟩
  · rintro ⟨m,hm,rfl⟩
    exact normal_moments_commuting_table hm

theorem commuting_normal_moment_bijection :
    Set.BijOn (@tableMoments ι)
      {p : Table ι | CommutingRealizable p ∧ SynchronousTable p} (normalTracialMomentSet ι) := by
  refine ⟨?_,?_,?_⟩
  · rintro p ⟨hp,hs⟩
    exact commuting_synchronous_normal_moments hp hs.synchronous
  · intro p hp q hq he
    rw [←binaryTable_reconstruct p hp.2,←binaryTable_reconstruct q hq.2,he]
  · intro m hm
    exact ⟨binaryTable m,normal_moments_commuting_table hm,rfl⟩

theorem physical_synchrony_iff (p : Table ι)
    (hp : FiniteTensorRealizable p ∨ p∈closure {q : Table ι | FiniteTensorRealizable q} ∨
      CommutingRealizable p) :
    SynchronousTable p ↔ ∀ i a b, a≠b → p i i a b=0 := by
  refine ⟨fun h => h.synchronous,?_⟩
  intro hs
  have hw : ∃ f : List ι → ℂ, IsTracialWordState f ∧ p=binaryTable (wordMoments f) := by
    rcases hp with hq | hqa | hqc
    · exact quantum_closure_word_realization (subset_closure hq) hs
    · exact quantum_closure_word_realization hqa hs
    · exact commuting_synchronous_word_model hqc hs
  rcases hw with ⟨f,hf,rfl⟩
  exact wordState_synchronous_table f hf

end SynchronousBinary.QuantumCorrelations
