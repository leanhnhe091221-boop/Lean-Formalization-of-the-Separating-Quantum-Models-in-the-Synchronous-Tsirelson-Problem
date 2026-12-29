import SynchronousBinary.Tsirelson.AppendixBModes
import SynchronousBinary.Tsirelson.EmbeddingAnchor
import SynchronousBinary.Tsirelson.BandTransfer
import SynchronousBinary.Tsirelson.PentagonalCriterion
import SynchronousBinary.Tsirelson.ContrastAssembly
import SynchronousBinary.Tsirelson.FiveComparison

/-! The failure of the five-cycle comparison forces a violating tuple on the
positive affine locus. The transfer argument is made before using the
five-cycle obstruction, so Theorem 5.1 is independent of this contradiction. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
namespace SynchronousBinary.Tsirelson.Five
open Restricted Filter MatrixAnalysis VonNeumannFactor
open scoped ComplexOrder CStarAlgebra Topology
open AppendixB

theorem chain (phys : Threshold.Physical.PhysicalInputFive) (h : Tests allTracial) :
    Band.ChainResponse (fun _ => Response.FaceTransfers) := by
  intro n hn z hz hp v e hi ho he
  obtain ⟨M,hm,heq⟩ := Response.Phys.chain_response phys n hn z hz hp v e hi ho he
  exact ⟨M,hm.of_ready (fun _ _ hf => Ready.of_all h hf),heq⟩

theorem cycle (phys : Threshold.Physical.PhysicalInputFive) (h : Tests allTracial) : C := by
  obtain ⟨ω,u,hu⟩ := certified_modes
  exact cycle_of_variation (central_enclosure hu.close)
    (Band.lemma_15_1 Band.universalRules (chain phys h) hu.ordered hu.mode)
    (Dual.Clusters.physical_cluster_variation _ (centralMatrix_symm u))

theorem obstruction (phys : Threshold.Physical.PhysicalInputFive) :
    ∃ (m : Moments (Fin 5)) (r : NormalTracialRealization m) (w : Fin 4 → ℝ) (σ t : ℝ),
      (∀ i, 0 < w i) ∧ 0 < t ∧
      (∑ i, w i • ((2:ℝ) • r.projections i.castSucc - 1)) =
        σ • (1 : r.algebra.toStarSubalgebra) + t • r.projections 4 ∧
      ¬ MatrixApproximable m := by
  by_contra hn
  apply not_C
  apply cycle phys
  intro X _ hX P hp w σ t hw ht he
  let m : Moments (Fin 5) := fun i j => (X.tr (P i * P j)).re
  let r : NormalTracialRealization m :=
    ⟨X.H,X.M,X.tr,X.one,X.cyc,hX.1,hX.2,
      mul_star_eq_one_of_faithful_trace X.tr.toLinearMap.toAddMonoidHom X.cyc hX.1,
      P,hp,fun _ _ => rfl⟩
  exact Classical.byContradiction fun h => hn ⟨m,r,w,σ,t,hw,ht,he,h⟩

theorem affine_relation {m : Moments (Fin 5)} (r : NormalTracialRealization m)
    (w : Fin 4 → ℝ) (σ t : ℝ)
    (he : (∑ i, w i • ((2:ℝ) • r.projections i.castSucc - 1)) =
        σ • (1 : r.algebra.toStarSubalgebra) + t • r.projections 4) :
    (-σ - ∑ i, w i) • (1 : r.algebra.toStarSubalgebra) +
      ∑ i, (Fin.snoc (fun j => 2*w j) (-t) : Fin 5 → ℝ) i • r.projections i = 0 := by
  simp only [smul_sub,smul_smul,mul_comm (w _) (2:ℝ),Finset.sum_sub_distrib,
    ← Finset.sum_smul] at he
  rw [Fin.sum_univ_castSucc (n := 4)]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  rw [sub_eq_iff_eq_add.mp he]
  change (-σ - ∑ i, w i) • (1 : r.algebra.toStarSubalgebra) +
    (σ • 1 + t • r.projections 4 + (∑ i, w i) • 1 + (-t) • r.projections 4) = 0
  module

end SynchronousBinary.Tsirelson.Five
