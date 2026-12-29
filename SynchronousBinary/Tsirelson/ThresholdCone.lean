import SynchronousBinary.Tsirelson.ThresholdRelease

/-! Passage to coefficient limits and positive difference quotients. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open Finset Filter
open scoped ComplexOrder

open scoped Topology
namespace Positions
abbrev Params := (Fin 5 → Fin 5 → ℝ) × (Fin 5 → ℝ)
abbrev Comparison (n : ℕ) := {Y : Moments (K n) // MatrixApproximable Y}
variable (n : ℕ) (b : Fin 4 → ℝ) (ℓ : ℝ)

lemma core_joint (X : Moments (K n)) :
    IsClosed {p : Params | ∃ Y : Moments (K n), MatrixApproximable Y ∧
      core n p.1 p.2 b ℓ Y ≤ core n p.1 p.2 b ℓ X} := by
  let : CompactSpace (Comparison n) := isCompact_iff_compactSpace.mp matrixApproximable_isCompact
  let S : Set (Params × Comparison n) := {q |
    core n q.1.1 q.1.2 b ℓ q.2.val ≤ core n q.1.1 q.1.2 b ℓ X}
  let T : Set (Params × Moments (K n)) := {q |
    core n q.1.1 q.1.2 b ℓ q.2 ≤ core n q.1.1 q.1.2 b ℓ X}
  have ht : IsClosed T := by
    unfold T core charge
    have e (p : Prop) [Decidable p] (a : ℝ) :
        (if p then a else 0) = (if p then (1:ℝ) else 0) * a := by split <;> simp
    have ea (i j : Fin 4) (q : Params × Moments (K n)) :
        (if i < j then q.1.1 i.castSucc j.castSucc else 0) =
        (if i < j then (1:ℝ) else 0) * q.1.1 i.castSucc j.castSucc := e _ _
    have eb (i j : Fin n) (q : Params × Moments (K n)) :
        (if i < j then q.1.2 0 else 0) = (if i < j then (1:ℝ) else 0) * q.1.2 0 := e _ _
    simp_rw [ea, eb]
    apply isClosed_le <;> fun_prop
  have hs : IsClosed S := ht.preimage
    (show Continuous (fun q : Params × Comparison n => (q.1, q.2.val)) from
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have he : {p : Params | ∃ Y : Moments (K n), MatrixApproximable Y ∧
      core n p.1 p.2 b ℓ Y ≤ core n p.1 p.2 b ℓ X} = Prod.fst '' S := by
    ext p
    constructor
    · rintro ⟨Y, hy, h⟩
      exact ⟨⟨p, ⟨Y, hy⟩⟩, h, rfl⟩
    · rintro ⟨⟨q, Y⟩, h, rfl⟩
      exact ⟨Y.val, Y.property, h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hs

lemma core_closed : IsClosed {p : Params | CoreTransfer p.1 p.2} := by
  unfold CoreTransfer
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_iInter fun b =>
    isClosed_iInter fun ℓ => isClosed_iInter fun X =>
      isClosed_iInter fun _ => core_joint n b ℓ X

variable {α : Type*} {l : Filter α} [l.NeBot] {C : Fin 5 → Fin 5 → ℝ} {t : Fin 5 → ℝ}
set_option maxHeartbeats 2800000 in
lemma CoreTransfer.limit {A : α → Fin 5 → Fin 5 → ℝ} {s : α → Fin 5 → ℝ}
    (hA : ∀ i j, Tendsto (fun a => A a i j) l (𝓝 (C i j)))
    (hs : ∀ i, Tendsto (fun a => s a i) l (𝓝 (t i)))
    (h : ∀ᶠ a in l, CoreTransfer (A a) (s a)) : CoreTransfer C t := by
  have hC : Tendsto A l (𝓝 C) := tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hA i)
  have ht : Tendsto s l (𝓝 t) := tendsto_pi_nhds.mpr hs
  have hp : Tendsto (fun a => (A a, s a)) l (𝓝 (C, t)) := hC.prodMk_nhds ht
  let T : Set Params := {p : Params | CoreTransfer p.1 p.2}
  have he : ∀ᶠ a in l, (A a, s a) ∈ T := h
  have hh : IsClosed T := core_closed
  have hv : (C,t) ∈ T := hh.mem_of_tendsto hp he
  exact hv

lemma core_scaled (C : Fin 5 → Fin 5 → ℝ) (t : Fin 5 → ℝ) (z : ℝ) (X : Moments (K n)) :
    core n (fun i j => z * C i j) (fun i => z * t i) (fun i => z * b i) (z * ℓ) X =
      z * core n C t b ℓ X := by
  unfold core charge
  rw [mul_add, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [mul_add, mul_sum, mul_assoc]
    congr 1
    exact sum_congr rfl fun j _ => by split_ifs <;> ring
  · refine sum_congr rfl fun k _ => ?_
    rw [mul_add, mul_add z (∑ _, _) _, mul_sum, mul_sum]
    congr 1
    · ring
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    exact sum_congr rfl fun j _ => by split_ifs <;> ring

lemma CoreTransfer.scaled (h : CoreTransfer C t) {z : ℝ} (hz : 0 < z) :
    CoreTransfer (fun i j => z * C i j) (fun i => z * t i) := by
  intro n hn b ℓ X r
  obtain ⟨Y, hy, hle⟩ := h n hn (fun i => b i / z) (ℓ / z) X r
  refine ⟨Y, hy, ?_⟩
  have h' := mul_le_mul_of_nonneg_left hle hz.le
  rw [← core_scaled, ← core_scaled] at h'
  simpa only [mul_div_cancel₀ _ hz.ne'] using h'

end Positions
end SynchronousBinary.Tsirelson.Threshold
