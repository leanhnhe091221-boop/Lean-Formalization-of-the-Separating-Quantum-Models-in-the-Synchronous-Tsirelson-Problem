/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Finite/HypergraphEmbeddingMap.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import SynchronousBinary.Reference.Finite.ReferenceFiniteHypergraph

/-! # Open embeddings as generalized hypergraph maps -/


namespace SynchronousBinary.Hypergraph

variable {V E W F : Type*} {H : Hypergraph V E} {K : Hypergraph W F}

def OpenEmbedding.toGeneralizedHom (ι : H.OpenEmbedding K) : H.GeneralizedHom K where
  vertex v := some (ι.vertex v)
  edge e := some (ι.edge e)
  retained v w hw := by
    have h : ι.vertex v = w := Option.some.inj hw
    subst w
    change (H.incidence v).filterMap (some ∘ ι.edge) = _
    rw [Multiset.filterMap_eq_map]
    exact ι.incidence v
  deleted v hv := by cases hv

end SynchronousBinary.Hypergraph
