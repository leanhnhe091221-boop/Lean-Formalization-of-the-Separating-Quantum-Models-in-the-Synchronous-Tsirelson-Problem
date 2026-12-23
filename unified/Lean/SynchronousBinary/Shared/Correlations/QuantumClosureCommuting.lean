import SynchronousBinary.Shared.Correlations.QuantumClosureWordCompactness
import SynchronousBinary.Shared.Correlations.QuantumClosureWordInput
import SynchronousBinary.Definitions.CommutingModel
import SynchronousBinary.Shared.Traces.TracialCommutingStrategy

/-! Synchronous limits of arbitrary finite quantum strategies have actual commuting models. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open CommutingStrategy TracialWords
open scoped ComplexOrder
variable {ι : Type}

theorem quantum_closure_word_realization {p : Table ι}
    (hp : p ∈ closure {q : Table ι | FiniteTensorRealizable q})
    (hs : ∀ i a b, a≠b → p i i a b=0) :
    ∃ f : List ι → ℂ, IsTracialWordState f ∧ p=binaryTable (wordMoments f) := by
  have hi : {q : Table ι | FiniteTensorRealizable q} ⊆ {q | ∃ f, CompatibleWordTable f q} :=
    fun _ hq => finiteTensorRealizable_word_witness hq
  have he := closure_minimal hi compatibleWordTable_exists_isClosed hp
  rcases he with ⟨f,hf⟩
  exact ⟨f,hf.synchronous hs⟩

theorem wordState_commuting_realizable (f : List ι → ℂ) (hf : IsTracialWordState f) :
    CommutingRealizable (binaryTable (wordMoments f)) := by
  have h := exists_commuting_strategy (gnsTrace f hf) (gnsTrace_one f hf)
    (gnsTrace_cyclic f hf) (gnsProjection f hf) (gnsProjection_isStarProjection f hf)
  rcases h with ⟨Ω,E,F,hΩ,hE,hF,hc,_,ht⟩
  refine ⟨(gnsTrace f hf).GNS,inferInstance,inferInstance,inferInstance,E,F,Ω,hΩ,hE,hF,hc,?_⟩
  funext i j a b
  calc
    _=(gnsTrace f hf (outcome (gnsProjection f hf i) a*outcome (gnsProjection f hf j) b)).re := ht i j a b
    _=binaryTable (fun i j => (gnsTrace f hf (gnsProjection f hf i*gnsProjection f hf j)).re) i j a b :=
      projection_table_identity (gnsTrace f hf).toLinearMap (gnsTrace_one f hf) _
        (fun i => (gnsProjection_isStarProjection f hf i).isIdempotentElem.eq) i j a b
    _=_ := by rw [gnsTrace_moments f hf]

theorem quantum_closure_commuting_realizable {p : Table ι}
    (hp : p ∈ closure {q : Table ι | FiniteTensorRealizable q})
    (hs : ∀ i a b, a≠b → p i i a b=0) : CommutingRealizable p := by
  have h := quantum_closure_word_realization hp hs
  rcases h with ⟨f,hf,rfl⟩
  exact wordState_commuting_realizable f hf

theorem commutingRealizable_of_synchronous_strategy {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E F : ι → H →L[ℂ] H) (Ω : H) (hΩ : ‖Ω‖=1)
    (hE : ∀ i, IsStarProjection (E i)) (hF : ∀ i, IsStarProjection (F i))
    (hc : ∀ i j, Commute (E i) (F j))
    (hs : ∀ i a b, a≠b → table E F Ω i i a b=0) : CommutingRealizable (table E F Ω) := by
  have h := (compatibleWordTable_of_strategy E F Ω hΩ hE hF hc).synchronous hs
  rw [h.2]
  exact wordState_commuting_realizable _ h.1

end SynchronousBinary.QuantumCorrelations
