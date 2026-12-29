import SynchronousBinary.Tsirelson.EmbeddingAnchor
import SynchronousBinary.Tsirelson.EmbeddingScore
import SynchronousBinary.Tsirelson.ThresholdConclusion
import SynchronousBinary.Tsirelson.PentagonalFinal

/-! The direct route from E₅ to the pentagon. We take an extreme
minimizing trace before the physical estimates. In §§13–15 the scalar
face and the comparison with a prescribed spectral law apply to every
normal tracial input. The §16 variation is then used on this law. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open AppendixB Filter Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Threshold

theorem proposition_11_2_of_E_five (h5 : E 5) {n : ℕ} (hn : 1 ≤ n)
    (A B D : ℝ) (x : Fin 4 → ℝ) (g d : ℝ)
    (hx : ∀ i, 0 < x i) (hg : 0 < g) (hd : 0 < d)
    (C : Moments (Fin 4)) (b : Fin 4 → ℝ) (a c L : ℝ)
    (hC : ∀ i j, C i j = Physical.parabola A B D (x i) (x j) - Physical.parabola A B D g d)
    (hp : Physical.parabola A B D (x 0) d - Physical.parabola A B D g d = -a)
    (hc : Physical.parabola A B D (x 1) d - Physical.parabola A B D g d - 2*(-a) = c)
    (ha : 0 < a) (hy : Monotone (grid (n := n) a (b 0) L c)) :
    SpectralTransfer n C b a (grid a (b 0) L c) :=
  (proposition_11_2_five Physical.physical_input_five hn A B D x g d hx hg hd
    C b a c L hC hp hc ha hy).general h5

/-- The admissible neighborhood of ε = 0 works for every later choice
of the oscillation and curvature parameters. -/
theorem lemma_11_3_of_E_five (h5 : E 5) (α : ℝ) {r : Fin 4 → ℝ}
    (hp : ∀ i, 0 < r i) (hr : r 0 ≠ r 1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {κ β U : ℝ}, 0 < κ → 0 ≤ β → β ≤ 1/32 → 2 ≤ U →
    ∀ μ : ℝ, (∀ i j, AnalyticAt ℝ (fun δ => coeff α r κ β (scale r ε) δ i j) 0) ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ),
        SpectralTransfer ⌊(U+6)/δ⌋₊ (coeff α r κ β (scale r ε) δ)
          (fun _ => κ*δ*(curve U μ β 0 - 1)) (κ*δ) (fun k => curve U μ β ((k.val+1:ℝ)*δ)) :=
  uniform_of_five Physical.physical_input_five h5 α hp hr

end Threshold

namespace Response.Phys

/-- The simple-spectrum anchor relaxes to the projection score (12.2)
for every linear perturbation. Every row of the response sums to zero. -/
theorem theorem_12_1 (h5 : E 5) {n : ℕ} (hn : 1 ≤ n) {L} (hL : Section n L)
    (α : ℝ) {r : Fin 4 → ℝ} (hp : ∀ i, 0 < r i) (hr : r 0 ≠ r 1) :
    UnrestrictedAnchor n L α r :=
  theorem_12_1_of_five Threshold.Physical.physical_input_five h5 hn hL α hp hr

theorem lemma_13_1 (h5 : E 5) : Band.ChainResponse (fun _ => FaceTransfers) :=
  lemma_13_1_of_five Threshold.Physical.physical_input_five h5

end Response.Phys

namespace Band
variable {ω : Fin 4 → ℝ} {u : Fin 4 → ℤ → ℝ}

theorem mixed_limits_of_E_five (h5 : E 5) (hω : StrictMono ω)
    (hu : ∀ i, SimpleMode (ω i) (u i)) : ResponseLimits (centralMatrix u) :=
  lemma_15_1 universalRules (Response.Phys.lemma_13_1 h5) hω hu

/-- The actual score (15.3), with all linear terms and the scalar
sum fixed on both sides. -/
theorem lemma_15_1_of_E_five (h5 : E 5) (hω : StrictMono ω)
    (hu : ∀ i, SimpleMode (ω i) (u i)) : BlockTransfers (centralMatrix u) :=
  block_transfers_of_limits (mixed_limits_of_E_five h5 hω hu)

theorem proposition_15_2_of_E_five (h5 : E 5) (hω : StrictMono ω)
    (hu : ∀ i, SimpleMode (ω i) (u i)) (b : Fin 4 → ℝ) (t : System) :
    ∃ w ∈ matrixLimits, law w = law t ∧
      (∀ k : ℕ, (w.2.trace (sumOp w ^ k)).re = (t.2.trace (sumOp t ^ k)).re) ∧
      cost (centralMatrix u) b w ≤ cost (centralMatrix u) b t :=
  four_of_block_transfers (lemma_15_1_of_E_five h5 hω hu) b t

end Band

/-- The E₅ ⇒ C direction of Theorem 1.4, via unrestricted
four-projection spectral transfer and the ordered cluster comparison. -/
theorem cycle_of_E_five (h5 : E 5) : C := by
  obtain ⟨ω,u,hu⟩ := certified_modes
  exact cycle_of_variation (central_enclosure hu.close)
    (Band.mixed_limits_of_E_five h5 hu.ordered hu.mode)
    (Dual.Clusters.physical_cluster_variation _ (centralMatrix_symm u))

end SynchronousBinary.Tsirelson
