import SynchronousBinary.Tsirelson.EmbeddingExtrema
import SynchronousBinary.Tsirelson.EmbeddingGeneral
import SynchronousBinary.Tsirelson.ContrastComplete

/-! Theorem 12.1 for arbitrary normal tracial inputs. The simple
spectrum is read on the traceless coordinate X. The actual sum
S = zI + X/2 has exactly the same eigenspaces. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Matrix Band Filter Topology
open scoped Matrix.Norms.Frobenius
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ}

def UnrestrictedAnchor (n : ℕ) (L : Fin 4 → V (2*n+1) → Mat (2*n+1)) (α : ℝ) (r : Fin 4 → ℝ) : Prop :=
    ∀ᶠ p in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 (0 : V (2*n+1)),
      p.2 = -(p.1 • grad (score (perturbation α r p.1) L) p.2) →
      ∀ (v : Family (2*n+1)) (e : Fin (2*n+1) → ℝ),
      Function.Injective e → ∀ hv : OrthoRows v,
      (∀ i, Eig p.2.val (e i) (v i)) →
      let A := response (1 + p.1 • hess (score (perturbation α r p.1) L) p.2) (eigVec v hv)
      (∀ i, ∑ j, A i j = 0) ∧ Transfers A

theorem anchor_of_transfer (hn : 1 ≤ n) {L} (hL : Section n L)
    (α : ℝ) {r : Fin 4 → ℝ} (hp : ∀ i, 0 < r i) (hr : r 0 ≠ r 1)
    (h : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (target : Data (2*n+1)),
      Moving α r ε (Nat.succ_pos _) target → Transfers target) :
    UnrestrictedAnchor n L α r := by
  have hx : ∀ᶠ x in 𝓝 (0 : V (2*n+1)), ‖x.val‖ < 1 :=
    ((space (2*n+1)).subtypeL.continuous.tendsto 0).norm.eventually
      (gt_mem_nhds (by simp))
  filter_upwards [moving_of_local (local_comparisons_of_trials local_trials)
    n hn L hL α r hp hr, h.prod_inl (𝓝 (0 : V (2*n+1))),
    hx.prod_inr (𝓝[>] (0:ℝ))] with p hm ht hx'
  intro hs v e hi hv heig
  obtain ⟨s,hsp,hsi,hse⟩ := anchor_spectrum hn p.2 hx' v e hi hv heig
  exact ⟨response_zero (Nat.succ_pos _) _ v hv,ht _ (hm hs v s hsp hsi hv hse)⟩

/-- The unrestricted route from (10.9). -/
theorem theorem_12_1_of_positions (phys : Threshold.Physical.PhysicalInput)
    (hn : 1 ≤ n) {L} (hL : Section n L)
    (α : ℝ) {r : Fin 4 → ℝ} (hp : ∀ i, 0 < r i) (hr : r 0 ≠ r 1) :
    UnrestrictedAnchor n L α r := by
  apply anchor_of_transfer hn hL α hp hr
  exact (transfers_general phys α hp hr).mono fun _ h => h (Nat.succ_pos _)

/-- The same statement from the physical construction restricted to
finite factors satisfying the five-projection test. -/
theorem theorem_12_1_of_five (phys : Threshold.Physical.PhysicalInputFive) (h5 : E 5)
    (hn : 1 ≤ n) {L} (hL : Section n L)
    (α : ℝ) {r : Fin 4 → ℝ} (hp : ∀ i, 0 < r i) (hr : r 0 ≠ r 1) :
    UnrestrictedAnchor n L α r := by
  apply anchor_of_transfer hn hL α hp hr
  exact (transfers_five phys α hp hr).mono fun _ h _ ht =>
    (h (Nat.succ_pos _) _ ht).general h5

/-- The case-II part of Lemma 13.1 with arbitrary tracial sources,
including the prescribed scalar sum. -/
theorem lemma_13_1_of_five (phys : Threshold.Physical.PhysicalInputFive) (h5 : E 5) :
    Band.ChainResponse (fun _ => FaceTransfers) := by
  intro n hn z hz hp v e hi ho he
  obtain ⟨M,hm,heq⟩ := chain_response phys n hn z hz hp v e hi ho he
  exact ⟨M,hm.general h5,heq⟩

end SynchronousBinary.Tsirelson.Response.Phys
