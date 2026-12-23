/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Pictures/MinimalStateRimGerm.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import SynchronousBinary.Reference.Pictures.Graphs.ReferencePicturesClosedMinimalOddState
import SynchronousBinary.Reference.Pictures.Graphs.ReferencePicturesMinimalRimGerm

/-! # Minimal stellar germs on actual odd row-graph states -/


namespace SynchronousBinary.Pictures.PortGraph.ClosedMinimalOddState

open scoped BigOperators

variable {R S : Type*} [DecidableEq R] [DecidableEq S] {A : SparseSystem R S}
    {G : SolutionGroup.RowGraph A [] []} (h : G.ClosedMinimalOddState)
    (C : Hypergraph.Cycle A.hypergraph) (a : G.RimDart C)

theorem exists_minimal_stellar_rim_germ (hc : C.Stellar A.rhs) :
    let D := G.rimSimpleCircuit C (by simp) (by simp) a
    ∃ s, ∃ g : SolutionGroup.RowDiagram A [] (D.frontierWord (!s)),
      (g.labels : Multiset R) =
        (∑ x : (D.germGraph h.dualEuler s).Hub,
          ([(D.germGraph h.dualEuler s).hubLabel x] : Multiset R)) ∧
      g.size = Fintype.card (D.germGraph h.dualEuler s).Hub ∧ g.sign = 0 ∧ g.Minimal ∧
      (D.germGraph h.dualEuler s).sign = 0 := by
  obtain ⟨s, g, hl, hn, hz, hm, hgs⟩ :=
    h.exists_minimal_zero_sign_germ (fun _ => by change 0 < 3; omega)
      (G.rimSimpleCircuit C (by simp) (by simp) a) (G.rimSimpleCircuit_stellar_sign C a hc)
  exact ⟨s, g, hl, hn, hz, hm, hgs⟩

end SynchronousBinary.Pictures.PortGraph.ClosedMinimalOddState
