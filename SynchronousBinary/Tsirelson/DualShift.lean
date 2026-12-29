import SynchronousBinary.Tsirelson.DualVariation
import SynchronousBinary.Tsirelson.PentagonalShift

/-! §16.3. Center the symmetry objective while keeping the central
matrix coordinates and polarization of Appendix B fixed. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open Response Filter

open AppendixB

def ShiftedChartIdentification (K : Moments (Fin 4)) : Prop :=
  ∀ u : AppendixB.Inputs, u.c = upperSix K → StrictMono u.t →
    (AppendixB.realK u).charpoly.roots = Finset.univ.val.map u.t →
    (AppendixB.realK u).charpoly.roots.Nodup →
    ∃ F : EntryForm, (∀ i j, F (i,i) (j,j) = polar u i j) ∧
      Charts (subtractMean K) spectralRank u.t F

theorem shifted_cluster_variation (K : Moments (Fin 4)) (h : ShiftedChartIdentification K) :
    ClusterVariation K := by
  intro u hu ht hp hn hK
  obtain ⟨F,hF,hchart⟩ := h u hu ht hp hn
  refine ⟨polar u,polar_symm u,polar_diff u,?_⟩
  have he : diagonalForm F = polar u := funext fun i => funext fun j => hF i j
  rw [← he]
  intro H hH hI hC N
  exact ordered_clusters _ spectralRank u.t F hchart ht (reflectionTransfer_center hK) N

theorem objective_center {V : Type*} [CStarAlgebra V] [PartialOrder V] (K : Moments (Fin 4))
    (θ : V →ₚ[ℂ] ℂ) (S : Fin 4 → V) :
    objective (subtractMean K) θ S = objective K θ S -
      Band.meanCross K * (θ ((∑ i, S i)^2)).re / 2 := by
  simp only [objective,subtractMean,sub_mul,Finset.sum_sub_distrib,pow_two,
    Finset.sum_mul,Finset.mul_sum,map_sum,Complex.re_sum]
  rw [Finset.sum_comm (f := fun i j => Band.meanCross K * (θ (S i * S j)).re)]
  ring

end SynchronousBinary.Tsirelson.Dual.Clusters
