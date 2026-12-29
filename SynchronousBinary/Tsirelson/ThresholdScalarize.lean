import SynchronousBinary.Tsirelson.ThresholdExtension

/-! A bounded number of additional projections makes the total sum scalar. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open Finset TracialUltrapower
open scoped ComplexOrder

def layerCount (I : Type) [Fintype I] := 12 * Fintype.card I + 1
abbrev Pads (I : Type) [Fintype I] := FillIdx (layerCount I)

variable {I : Type} [Fintype I] {X : Moments I} (r : NormalTracialRealization X)
abbrev source := asModel r.trace r.normalized r.cyclic

theorem scalarize :
    ∃ (E : Extension (source r)) (Q : Pads I → E.A) (η : ℝ),
      (∀ j, IsStarProjection (Q j)) ∧ (∀ j, E.trace (Q j) = 1/2) ∧
      0 < η ∧ η ≤ Fintype.card I + (Fintype.card (Pads I) : ℝ)/2 ∧
      (∑ i, E.π (r.projections i)) + ∑ j, Q j = (η:ℂ) • 1 := by
  let Y := ∑ i, r.projections i
  have hY : 0 ≤ Y := sum_nonneg fun i _ => (r.isProjection i).nonneg
  have ht : 0 ≤ r.trace Y := r.trace.map_nonneg hY
  have ht' : ((r.trace Y).re : ℂ) = r.trace Y := Complex.conj_eq_iff_re.mp ht.star_eq
  let x := r.trace Y • (1 : r.algebra.toStarSubalgebra) - Y
  have hx : IsSelfAdjoint x := by
    unfold x
    exact (ht.isSelfAdjoint.smul (IsSelfAdjoint.one _)).sub hY.isSelfAdjoint
  have hz : r.trace x = 0 := by simp [x, r.normalized]
  have hb : ‖Y‖ ≤ (Fintype.card I : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using sum_le_sum (s := univ) (fun i _ => (r.isProjection i).norm_le)
  have hc : ‖r.trace Y‖ ≤ (Fintype.card I : ℝ) :=
    (norm_trace_le_traceTwoNorm r.trace r.normalized Y).trans
      ((traceTwoNorm_le r.trace r.normalized Y).trans hb)
  have hn : ‖x‖ ≤ 2*(Fintype.card I : ℝ) := by
    rw [two_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hb)
    let : Nontrivial r.algebra.toStarSubalgebra := ⟨⟨1, 0, fun h => one_ne_zero
      (r.normalized.symm.trans ((congrArg r.trace h).trans (map_zero _)))⟩⟩
    rw [norm_smul, norm_one, mul_one]
    exact hc
  obtain ⟨E, Q, hp, hq, he⟩ := tracial_filler r.trace r.normalized r.cyclic
    (layerCount I) (Nat.succ_pos _) (by unfold layerCount; push_cast; linarith) r.faithful hx hn hz
  have hpos : 0 < (Fintype.card (Pads I) : ℝ) := by
    simp only [Pads, FillIdx, Fintype.card_prod, Fintype.card_fin, layerCount]
    positivity
  let η := (r.trace Y).re + (Fintype.card (Pads I) : ℝ)/2
  refine ⟨E, Q, η, hp, hq, add_pos_of_nonneg_of_pos ht.1 (half_pos hpos),
    add_le_add_left ((Complex.re_le_norm _).trans hc) _, ?_⟩
  have h : (∑ j, Q j) - ((Fintype.card (Pads I) : ℂ) * (1/2)) • (1:E.A) =
      r.trace Y • (1:E.A) - ∑ i, E.π (r.projections i) := by
    rw [sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, show x = r.trace Y • (1 : r.algebra.toStarSubalgebra) - Y by rfl,
      map_sub, map_smul, map_one] at he
    unfold Y at he
    rw [map_sum E.π] at he
    exact he
  simp only [η, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat,
    ht', add_smul, ← mul_one_div (Fintype.card (Pads I) : ℂ) 2]
  rw [sub_eq_iff_eq_add.mp h]
  abel

end SynchronousBinary.Tsirelson.Threshold
