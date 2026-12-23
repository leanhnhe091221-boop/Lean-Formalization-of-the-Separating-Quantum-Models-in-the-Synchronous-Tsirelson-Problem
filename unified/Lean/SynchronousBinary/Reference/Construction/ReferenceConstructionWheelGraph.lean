/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Construction/WheelGraph.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import SynchronousBinary.Reference.Construction.ReferenceConstructionWheelDiagram
import SynchronousBinary.Reference.Pictures.Combinatorics.ReferencePicturesSolutionGraph

/-! # Finite graphs extracted from diagrams over the actual numbered wheel system -/


namespace SynchronousBinary.Construction

abbrev SigmaGraph := SolutionGroup.RowGraph numberedSystem

theorem sigmaGraph_hub_degree {u v : List (Fin 1889684)} (G : SigmaGraph u v) (h : G.Hub) :
    G.degree (.inr (.inl h)) = 3 := SolutionGroup.rowGraph_hub_degree numberedSystem G h

theorem sigmaDiagram_graph_sign {u v : List (Fin 1889684)} (d : SigmaDiagram u v) :
    d.graph.sign = d.character (rowEquiv oddRow) :=
  d.graph_sign.trans (sigmaDiagram_sign d)

theorem sigmaDiagram_graph_hub_card {u v : List (Fin 1889684)} (d : SigmaDiagram u v) :
    Fintype.card d.graph.Hub = d.size := d.graph_hub_card

theorem J_sigma_eq_one_iff_closed_minimal_odd_extracted_graph :
    J_sigma = 1 ↔ ∃ d : SigmaDiagram [] [], d.graph.sign = 1 ∧ d.Minimal := by
  simp only [Pictures.Diagram.graph_sign]
  exact J_sigma_eq_one_iff_closed_minimal_odd_diagram

end SynchronousBinary.Construction
