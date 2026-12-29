import SynchronousBinary.Tsirelson.FiveReady
import SynchronousBinary.Tsirelson.ThresholdFactor

/-! A bounded number of additional projections makes the total sum scalar. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open Finset TracialUltrapower
open scoped ComplexOrder

open Restricted VonNeumannFactor
variable {I : Type} [Fintype I] {X : Moments I} (r : NormalTracialRealization X)
def asSpace : Space.{0} where
  H := r.Hilbert
  M := r.algebra
  tr := r.trace
  one := r.normalized
  cyc := r.cyclic

omit [Fintype I] in
theorem fills_in_class {S : Five.Source}
    (extend : ∀ {Y : Space.{0}}, InClass (asSpace r) Y → S Y)
    {a : r.algebra.toStarSubalgebra} {R : ℝ} (ha : IsSelfAdjoint a)
    (hb : ‖a‖ ≤ R) (hz : r.trace a = 0) (L : ℕ) (hL : 0 < L) (hr : 6 * R ≤ L)
    (hf : IsFactor r.algebra) :
    ∃ (E : Extension (source r)) (Q : FillIdx L → E.A),
      IsFactor E.algebra ∧ S ⟨E.Hilbert,E.algebra,E.trace,E.normalized,E.cyclic⟩ ∧ (∀ j, IsStarProjection (Q j)) ∧
      (∀ j, E.trace (Q j) = 1/2) ∧ ∑ j, (Q j - (1/2:ℂ) • 1) = E.π a := by
  obtain ⟨Y, φ, hcl, hfac, hfaith, hn, htr, Q, hp, hq, he⟩ :=
    Factor.factor_fills (asSpace r) hf (a := a) ha hb L hL hr
  have hi : Function.Injective φ := by
    intro x y hy
    apply sub_eq_zero.mp
    apply r.faithful
    change (asSpace r).tr _ = 0
    rw [← htr, map_mul, map_sub, hy, sub_self, mul_zero, map_zero]
  let E : Extension (source r) := {
    Hilbert := Y.H
    algebra := Y.M
    trace := Y.tr
    normalized := Y.one
    cyclic := Y.cyc
    faithful := hfaith
    normal := hn
    finite := MatrixAnalysis.mul_star_eq_one_of_faithful_trace Y.tr.toLinearMap.toAddMonoidHom Y.cyc hfaith
    π := φ
    pres := htr
    inj := hi }
  refine ⟨E, Q, hfac, extend hcl, hp, hq, ?_⟩
  have hz' : (asSpace r).tr a = 0 := hz
  rw [htr, hz', zero_smul, sub_zero] at he
  exact he

theorem scalarize_in_class {S : Five.Source}
    (extend : ∀ {Y : Space.{0}}, InClass (asSpace r) Y → S Y)
    (hf : IsFactor r.algebra) :
    ∃ (E : Extension (source r)) (Q : Pads I → E.A) (η : ℝ),
      IsFactor E.algebra ∧ S ⟨E.Hilbert,E.algebra,E.trace,E.normalized,E.cyclic⟩ ∧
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
  obtain ⟨E, Q, hfac, htest', hp, hq, he⟩ := fills_in_class r extend hx hn hz
    (layerCount I) (Nat.succ_pos _) (by unfold layerCount; push_cast; linarith) hf
  have hpos : 0 < (Fintype.card (Pads I) : ℝ) := by
    simp only [Pads, FillIdx, Fintype.card_prod, Fintype.card_fin, layerCount]
    positivity
  let η := (r.trace Y).re + (Fintype.card (Pads I) : ℝ)/2
  refine ⟨E, Q, η, hfac, htest', hp, hq, add_pos_of_nonneg_of_pos ht.1 (half_pos hpos),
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

omit [Fintype I] in
theorem five_fills {a : r.algebra.toStarSubalgebra} {R : ℝ} (ha : IsSelfAdjoint a)
    (hb : ‖a‖ ≤ R) (hz : r.trace a = 0) (L : ℕ) (hL : 0 < L) (hr : 6 * R ≤ L)
    (hf : IsFactor r.algebra) (htest : AmplificationTest r.trace 5) :
    ∃ (E : Extension (source r)) (Q : FillIdx L → E.A),
      IsFactor E.algebra ∧ AmplificationTest E.trace 5 ∧ (∀ j, IsStarProjection (Q j)) ∧
      (∀ j, E.trace (Q j) = 1/2) ∧ ∑ j, (Q j - (1/2:ℂ) • 1) = E.π a :=
  fills_in_class r (S := fun Y => AmplificationTest Y.tr 5)
    (fun h => h.amplificationTest htest) ha hb hz L hL hr hf

theorem scalarize_five (hf : IsFactor r.algebra) (htest : AmplificationTest r.trace 5) :
    ∃ (E : Extension (source r)) (Q : Pads I → E.A) (η : ℝ),
      IsFactor E.algebra ∧ AmplificationTest E.trace 5 ∧
      (∀ j, IsStarProjection (Q j)) ∧ (∀ j, E.trace (Q j) = 1/2) ∧
      0 < η ∧ η ≤ Fintype.card I + (Fintype.card (Pads I) : ℝ)/2 ∧
      (∑ i, E.π (r.projections i)) + ∑ j, Q j = (η:ℂ) • 1 :=
  scalarize_in_class r (S := fun Y => AmplificationTest Y.tr 5)
    (fun h => h.amplificationTest htest) hf

end SynchronousBinary.Tsirelson.Threshold
