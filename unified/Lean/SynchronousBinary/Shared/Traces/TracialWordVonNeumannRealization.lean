import SynchronousBinary.Shared.Traces.TracialGNSVonNeumannRealization
import SynchronousBinary.Shared.Traces.TracialWordRealization

/-! Apply the general finite von Neumann extension to a tracial word state, preserving every word. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.TracialWords
open FourWordSpan
open scoped ComplexOrder
variable {ι : Type*} (f : List ι → ℂ) (hf : IsTracialWordState f)

theorem exists_vonNeumann_word_realization :
    ∃ (M : VonNeumannAlgebra (gnsTrace f hf).GNS) (ν : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (P : ι → M.toStarSubalgebra),
      ν 1=1 ∧ (∀ a b, ν (a*b)=ν (b*a)) ∧
      (∀ a, ν (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnProjections M ν ∧
      (∀ V : M.toStarSubalgebra, star V*V=1 → V*star V=1) ∧
      (∀ i, IsStarProjection (P i)) ∧ (∀ w : List ι, ν (w.map P).prod=f w) := by
  let τ := gnsTrace f hf
  let ht : ∀ a b, τ (a*b)=τ (b*a) := gnsTrace_cyclic f hf
  let M := TracialGNS.vonNeumannAlgebra τ ht
  let ν := TracialGNS.vonNeumannTrace τ ht
  let π := TracialGNS.intoVonNeumann τ ht
  refine ⟨M,ν,(fun i => π (gnsProjection f hf i)),
    (TracialGNS.vonNeumannTrace_one τ ht).trans (gnsTrace_one f hf),
    TracialGNS.vonNeumannTrace_cyclic τ ht,TracialGNS.vonNeumannTrace_faithful τ ht,
    TracialGNS.vonNeumannTrace_normal τ ht,TracialGNS.vonNeumann_isometry_unitary τ ht,
    (fun i => (gnsProjection_isStarProjection f hf i).map π),?_⟩
  intro w
  have he : (w.map (fun i => π (gnsProjection f hf i))).prod=π (wordValue (gnsProjection f hf) w) := by
    simp only [wordValue, map_list_prod, List.map_map, Function.comp_def]
  exact (congrArg ν he).trans
    ((TracialGNS.vonNeumannTrace_into τ ht _).trans (gnsTrace_word f hf w))

end SynchronousBinary.TracialWords
