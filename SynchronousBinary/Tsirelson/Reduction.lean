import SynchronousBinary.Tsirelson.Gaps
import SynchronousBinary.Tsirelson.SplitComparison
import SynchronousBinary.Tsirelson.SymmetryLaw
import SynchronousBinary.Tsirelson.DualWitness
import SynchronousBinary.Tsirelson.ResponseSelection
import SynchronousBinary.Tsirelson.AppendixBSpectrum
import SynchronousBinary.Tsirelson.WeightedTriangle

/-! The two directions of the reduction, with the outstanding analytic
inputs made explicit. No sign, obstruction or cycle transfer is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
namespace SynchronousBinary.Tsirelson
open Filter Topology
open scoped ComplexOrder CStarAlgebra

def OrderedClusters (M : Dual.Coeff) : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
    τ 1 = 1 → (∀ a b, τ (a*b) = τ (b*a)) → (∀ a, τ (star a*a) = 0 → a = 0) →
    VonNeumannProjection.NormalOnPositive N τ →
    (∀ V, star V * V = (1 : N.toStarSubalgebra) → V * star V = 1) →
    ∀ Z : Fin 5 → N.toStarSubalgebra, (∀ i, IsSelfAdjoint (Z i)) → (∑ i, Z i) = 0 →
      Response.ClusterComparison τ M Z

theorem cycle_of_clusters (M : Dual.Coeff) (sym : ∀ i j, M i j = M j i)
    (signs : ∀ i, Dual.diff M i (i+2) < 0) (h : OrderedClusters M) : C := by
  by_contra hc
  obtain ⟨H,hN,hI,hC,N,τ,h1,ht,hf,hno,hfin,Z,η,hz,h0,hη,hgap⟩ :=
    lemma_16_2 M sym signs hc
  obtain ⟨d,hd,W,hw,hw0,hq⟩ :=
    Response.extract_competitor τ h1 M Z (h N τ h1 ht hf hno hfin Z hz h0)
  linarith only [hgap d hd W hw hw0,hq,hη]

/-- Mixed coefficient limits needed in §§7–15. -/
def ResponseLimits (K : Moments (Fin 4)) : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → ∀ γ L : ℝ, 0 < γ → γ < 1 → 20 < L →
    ∃ A : ℕ → Response.Data (Band.slots n m), (∀ k, Response.FaceTransfers (A k)) ∧
      ∀ i j, i ≠ j → Tendsto (fun k => A k i j - (L/4+1)) atTop
        (𝓝 (Band.block n m K γ L i j))

def upperSix (K : Moments (Fin 4)) : Fin 6 → ℝ :=
  ![K 0 1, K 0 2, K 0 3, K 1 2, K 1 3, K 2 3]

def CentralEnclosure (K : Moments (Fin 4)) : Prop :=
  ∀ i, |upperSix K i * AppendixB.scale - AppendixB.centralMid i| ≤ (AppendixB.centralRadius : ℝ)

/-- Identification with the concrete polarization and the compact
second-order cluster comparison of §16.3. -/
def ClusterVariation (K : Moments (Fin 4)) : Prop :=
  ∀ u : AppendixB.Inputs, u.c = upperSix K → StrictMono u.t →
    (AppendixB.realK u).charpoly.roots = Finset.univ.val.map u.t →
    (AppendixB.realK u).charpoly.roots.Nodup → Band.ReflectionTransfer K →
    ∃ M : Dual.Coeff, (∀ i j, M i j = M j i) ∧
      (∀ i, Dual.diff M i (i+2) = (AppendixB.mixed i).eval u) ∧ OrderedClusters M

theorem cycle_of_variation {K : Moments (Fin 4)} (hc : CentralEnclosure K)
    (hr : ResponseLimits K) (hv : ClusterVariation K) : C := by
  obtain ⟨u,hu,ht,hp,hn,hs⟩ := AppendixB.finite_sign_test (upperSix K) hc
  obtain ⟨M,sym,hd,h⟩ := hv u hu ht hp hn
    (Band.reflection_transfer (Band.block_transfers_of_limits hr))
  refine cycle_of_clusters M sym ?_ h
  intro i
  rw [hd]
  exact lt_trans (hs i).1 (by norm_num)

theorem reduction_of_estimates {K : Moments (Fin 4)}
    (hs : Split.CornerEstimate Split.Cycle.M 1 Split.Cycle.x Split.Cycle.y)
    (hc : CentralEnclosure K) (hr : E 5 → ResponseLimits K) (hv : ClusterVariation K) :
    CycleReduction :=
  reduction_of_split_and_transfer (Split.pentagon_of_corner hs)
    (fun e => cycle_of_variation hc (hr e) hv)

theorem dichotomy_of_estimates {K : Moments (Fin 4)}
    (hs : Split.CornerEstimate Split.Cycle.M 1 Split.Cycle.x Split.Cycle.y)
    (hc : CentralEnclosure K) (hr : E 5 → ResponseLimits K) (hv : ClusterVariation K) :
    Dichotomy :=
  dichotomy_of_cycle_reduction (reduction_of_estimates hs hc hr hv)

theorem weighted_classification_of_corner
    (hs : Split.CornerEstimate Split.Cycle.M 1 Split.Cycle.x Split.Cycle.y)
    (horn : Weighted.HornPair) {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    (CycleTransfer w ↔ n = 3 ∨ Even n) ∧
    (n ≠ 3 → Odd n → Weighted.HasFiniteGap (Weighted.cycleObjective w)) :=
  Weighted.cycle_classification horn (not_cycle_of_splitting (Split.pentagon_of_corner hs)) hn w hw

end SynchronousBinary.Tsirelson
