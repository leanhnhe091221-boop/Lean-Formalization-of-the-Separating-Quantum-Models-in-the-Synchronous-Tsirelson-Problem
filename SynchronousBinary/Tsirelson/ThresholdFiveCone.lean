import SynchronousBinary.Tsirelson.ThresholdTransfer
import SynchronousBinary.Tsirelson.ThresholdFive

/-! Closedness and scaling for a fixed source factor satisfying the five
projection test. Only the matrix competitors vary in the compactness argument. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Threshold
open Filter Band MatrixAnalysis
open scoped ComplexOrder Topology CStarAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Positions
variable {α : Type*} {l : Filter α} [l.NeBot] {C : Fin 5 → Fin 5 → ℝ} {t : Fin 5 → ℝ}
set_option maxHeartbeats 2800000 in
lemma CoreTransferFive.limit {A : α → Fin 5 → Fin 5 → ℝ} {s : α → Fin 5 → ℝ}
    (hA : ∀ i j, Tendsto (fun a => A a i j) l (𝓝 (C i j)))
    (hs : ∀ i, Tendsto (fun a => s a i) l (𝓝 (t i)))
    (h : ∀ᶠ a in l, CoreTransferFive (A a) (s a)) : CoreTransferFive C t := by
  have hC : Tendsto A l (𝓝 C) := tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hA i)
  have ht : Tendsto s l (𝓝 t) := tendsto_pi_nhds.mpr hs
  have hp : Tendsto (fun a => (A a, s a)) l (𝓝 (C, t)) := hC.prodMk_nhds ht
  let T : Set Params := {p : Params | CoreTransferFive p.1 p.2}
  have he : ∀ᶠ a in l, (A a, s a) ∈ T := h
  have hh : IsClosed T := by
    unfold T CoreTransferFive
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_iInter fun b =>
      isClosed_iInter fun ℓ => isClosed_iInter fun X => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_iInter fun _ => core_joint n b ℓ X
  have hv : (C,t) ∈ T := hh.mem_of_tendsto hp he
  exact hv

lemma CoreTransferFive.scaled (h : CoreTransferFive C t) {z : ℝ} (hz : 0 < z) :
    CoreTransferFive (fun i j => z * C i j) (fun i => z * t i) := by
  intro n hn b ℓ X r hr h5
  obtain ⟨Y, hy, hle⟩ := h n hn (fun i => b i / z) (ℓ / z) X r hr h5
  refine ⟨Y, hy, ?_⟩
  have h' := mul_le_mul_of_nonneg_left hle hz.le
  rw [← core_scaled, ← core_scaled] at h'
  simpa only [mul_div_cancel₀ _ hz.ne'] using h'

section
variable {n : ℕ} (C : Fin 5 → Fin 5 → ℝ) (t : Fin 5 → ℝ) (b : Fin 4 → ℝ)
theorem spectral_of_core_five (hT : CoreTransferFive C t) (hn : 1 ≤ n)
    {a : ℝ} (ha : 0 < a) (hp : t 0 = -a) (L : ℝ)
    (hy : Monotone (grid (n := n) a (b 0) L (t 1 - 2*t 0))) :
    SpectralTransferFive n (cutBlock C) b a (grid a (b 0) L (t 1 - 2*t 0)) := by
  intro z hr h5
  let c := t 1 - 2*t 0
  let ℓ := a * (1+L)
  let f : Fin n → ℝ := fun k => charge t b ℓ (k.val+1)
  have hlin : f = linear a (b 0) L c := by
    funext k
    simp [f, ℓ, c, charge, linear]
  have hgrid (k : Fin n) : f k - a*k.val = a * grid a (b 0) L c k := by
    rw [hlin, grid_identity ha]
  obtain ⟨U, hu, he⟩ := (multiple_threshold_minimum z.2.algebra z.2.trace z.2.cyclic
    (sumOp z) (sum_nonneg z).isSelfAdjoint ha.le f _ hgrid hy).1
  obtain ⟨Y, hyY, hle⟩ := hT n hn b ℓ _ (realize z U hu) hr h5
  obtain ⟨w, hw, V, hv, rfl⟩ := from_approx hyY
  refine ⟨w, hw, ?_⟩
  rw [interaction_eq _ _ _ _ w V hv, interaction_eq _ _ _ _ z U hu, hp, neg_neg] at hle
  change baseScore _ _ _ _ + auxiliary w.2.trace (sumOp w) a f V ≤
    baseScore _ _ _ _ + auxiliary z.2.trace (sumOp z) a f U at hle
  rw [he] at hle
  exact (add_le_add_right (penalty_le_auxiliary w.2.trace w.2.cyclic (sumOp w)
    (sum_nonneg w).isSelfAdjoint ha.le f _ hgrid V hv) _).trans hle

end
end Positions
end SynchronousBinary.Tsirelson.Threshold
