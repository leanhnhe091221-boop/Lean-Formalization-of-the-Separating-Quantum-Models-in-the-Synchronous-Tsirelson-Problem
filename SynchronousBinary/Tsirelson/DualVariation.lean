import SynchronousBinary.Tsirelson.DualBridge

/-! The identification of the physical chart in the eigenbasis suffices
for the five-variable cluster variation in the main reduction. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open Response Filter

open AppendixB

/-- The only ingredient above the symmetry comparison is now the local
five-dimensional chart, including its quadratic restriction in the
physical basis. -/
def ChartIdentification (K : Moments (Fin 4)) : Prop :=
  ∀ u : AppendixB.Inputs, u.c = upperSix K → StrictMono u.t →
    (AppendixB.realK u).charpoly.roots = Finset.univ.val.map u.t →
    (AppendixB.realK u).charpoly.roots.Nodup →
    ∃ F : EntryForm, (∀ i j, F (i,i) (j,j) = polar u i j) ∧ Charts K spectralRank u.t F

theorem cluster_variation (K : Moments (Fin 4)) (h : ChartIdentification K) :
    ClusterVariation K := by
  intro u hu ht hp hn hK
  obtain ⟨F,hF,hchart⟩ := h u hu ht hp hn
  refine ⟨polar u,polar_symm u,polar_diff u,?_⟩
  have he : diagonalForm F = polar u := funext fun i => funext fun j => hF i j
  rw [← he]
  intro H hH hI hC N
  exact ordered_clusters K spectralRank u.t F hchart ht hK N

end SynchronousBinary.Tsirelson.Dual.Clusters
