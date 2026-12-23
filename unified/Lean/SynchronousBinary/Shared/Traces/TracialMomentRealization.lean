import SynchronousBinary.Shared.Traces.TracialMomentCompactness

/-! The compact set can equivalently be specified by actual faithful
C⋆-algebra realizations, without referring to word-state inequalities. -/
noncomputable section
namespace SynchronousBinary.TracialWords
variable {ι : Type*}

theorem mem_tracialMomentSet_iff (m : Moments ι) :
    m ∈ tracialMomentSet ι ↔
      ∃ (f : List ι → ℂ) (r : FaithfulTracialRealization f),
        (fun i j => (r.trace (r.projections i*r.projections j)).re) = m := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨f,faithfulRealization f hf,gnsTrace_moments f hf⟩
  · rintro ⟨f,r,rfl⟩
    exact cstar_moments_mem r.trace r.normalized r.cyclic r.projections r.isProjection

theorem faithful_tracial_moments_isCompact :
    IsCompact {m : Moments ι | ∃ (f : List ι → ℂ) (r : FaithfulTracialRealization f),
      (fun i j => (r.trace (r.projections i*r.projections j)).re) = m} := by
  convert tracialMomentSet_isCompact (ι := ι) using 1
  ext m
  exact (mem_tracialMomentSet_iff m).symm

end SynchronousBinary.TracialWords
