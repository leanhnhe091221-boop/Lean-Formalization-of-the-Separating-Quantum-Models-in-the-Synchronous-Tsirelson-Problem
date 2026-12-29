import SynchronousBinary.Tsirelson.ThresholdDoubled

/-! Exact centered fillers pass to tracial products and to trace-preserving conjugates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
namespace SynchronousBinary.Tsirelson.Threshold
open Weighted Restricted VonNeumannFactor
open scoped ComplexOrder

namespace Factor
open Filter TracialUltrapower
open scoped Topology

def Centered (X : Space.{0}) (L : ℕ) (a : X.Alg) : Prop :=
  ∃ Q : FillIdx L → X.Alg, (∀ j, IsStarProjection (Q j)) ∧
    (∀ j, X.tr (Q j) = 1/2) ∧ (∑ j, (Q j - (1/2:ℂ) • 1)) = a - X.tr a • 1

variable {X : Space.{0}} {L : ℕ} {a : X.Alg}

theorem Centered.conjugate (h : Centered X L a) (U : unitary X.Alg) :
    Centered X L (Unitary.conjStarAlgAut ℂ _ U a) := by
  let F := Unitary.conjStarAlgAut ℂ _ U
  have ht (b : X.Alg) : X.tr (F b) = X.tr b := by
    change X.tr (U.val * b * star U.val) = _
    rw [X.cyc, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
  obtain ⟨Q, hp, hq, he⟩ := h
  refine ⟨fun i => F (Q i), fun i => (hp i).map F.toStarAlgHom, fun i => (ht _).trans (hq i), ?_⟩
  rw [ht]
  simpa only [map_sum, map_sub, map_smul, map_one] using congrArg F he

abbrev ultra := hyperfilter ℕ
lemma ultra_top : (ultra : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
variable (A : ℕ → Space.{0})

def projSeq (P : ∀ k, (A k).Alg) (hp : ∀ k, IsStarProjection (P k)) : Sections A :=
  bounded A P 1 (fun k => (hp k).norm_le)

theorem seq_proj (P : ∀ k, (A k).Alg) (hp : ∀ k, IsStarProjection (P k)) :
    IsStarProjection (projSeq A P hp) :=
  ⟨Restricted.ext _ _ _ (fun k => (hp k).isIdempotentElem.eq),
    Restricted.ext _ _ _ (fun k => (hp k).isSelfAdjoint.star_eq)⟩

theorem centered_product (S : Sections A) (h : ∀ k, Centered (A k) L (S k)) :
    Centered (product A ultra) L (mk A ultra S) := by
  unfold Centered at h
  choose Q hp hq he using h
  let P (j : FillIdx L) := projSeq A (fun k => Q k j) (fun k => hp k j)
  refine ⟨fun j => mk A ultra (P j), fun j => (seq_proj A _ _).map _, ?_, ?_⟩
  · intro j
    apply tendsto_nhds_unique (trace_tendsto A ultra (P j))
    exact tendsto_const_nhds.congr fun k => (hq k j).symm
  let c := (product A ultra).tr (mk A ultra S)
  let R := ∑ j, (P j - (1/2:ℂ) • 1)
  have hz : mk A ultra (R - (S - c • 1)) = 0 := by
    apply (mk_eq_zero_iff _ _ _).mpr
    have hv (k) : (R - (S - c • 1)) k = (c - (A k).tr (S k)) • (1 : (A k).Alg) := by
      change eval A k (R - (S - c • 1)) = _
      have e (j) : eval A k (P j) = Q k j := rfl
      have e' : eval A k S = S k := rfl
      simp only [R, map_sub, map_smul, map_one, map_sum, e, e', he, sub_smul]
      abel
    have hi : Tendsto (fun k => ‖c - (A k).tr (S k)‖) (ultra : Filter ℕ) (𝓝 0) := by
      simpa only [c, sub_self, norm_zero] using ((trace_tendsto A ultra S).const_sub c).norm
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hi
    refine (traceTwoNorm_le (A k).tr (A k).one _).trans ?_
    rw [hv, norm_smul, norm_one, mul_one]
  rw [map_sub, sub_eq_zero] at hz
  simpa only [R, c, map_sum, map_sub, map_smul, map_one] using hz

theorem centered_limit (X : Space.{0}) {S : ℕ → X.Alg} {b : X.Alg}
    (h : ∀ k, Centered X L (S k)) (ht : Tendsto S atTop (𝓝 b)) :
    Centered (product (fun _ => X) ultra) L (mk (fun _ => X) ultra (constant X b)) := by
  let B := fun _ : ℕ => X
  obtain ⟨K, hK⟩ := (Metric.isBounded_range_of_tendsto S ht).exists_norm_le
  let s := bounded B S K (fun i => hK _ (Set.mem_range_self i))
  have he : mk B ultra s = mk B ultra (constant X b) := by
    rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
    have hd : Tendsto (fun k => ‖S k - b‖) (ultra : Filter ℕ) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using ((ht.sub_const b).norm.mono_left ultra_top)
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun k => traceTwoNorm_le X.tr X.one (S k - b)) hd
  rw [← he]
  exact centered_product B s h

end Factor
end SynchronousBinary.Tsirelson.Threshold
