import SynchronousBinary.VonNeumannPositivePartTrace
import Mathlib.Tactic

/-! Section 4.1. A uniform spectral mesh for positive elements, constructed
by iterating the positive part and the closed-range support, entirely in
the original von Neumann algebra. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted
open OperatorSupport VonNeumannOrder TracialPositivePart
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (N : VonNeumannAlgebra H)

private lemma cut_step {x : N.toStarSubalgebra} (hx : 0 ≤ x)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hb : x ≤ (u+t) • (1 : N.toStarSubalgebra)) :
    let y := (x - t • (1 : N.toStarSubalgebra))⁺
    0 ≤ y ∧ y ≤ u • (1 : N.toStarSubalgebra) ∧
    y + t • support N y ≤ x ∧ x ≤ y + t • support N x ∧ support N y ≤ support N x := by
  let z := x - t • (1 : N.toStarSubalgebra)
  let y := z⁺
  let P := support N y
  let Q := support N x
  have hz : IsSelfAdjoint z := hx.isSelfAdjoint.sub ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _))
  have hy : 0 ≤ y := CFC.posPart_nonneg _
  have hp : IsStarProjection P := support_isProjection _ _
  have hq : IsStarProjection Q := support_isProjection _ _
  have hpz : P*z = y := positive_support_mul N z hz
  have hzp : z*P = y := by
    simpa only [star_mul, hz.star_eq, hp.isSelfAdjoint.star_eq, hy.isSelfAdjoint.star_eq]
      using congrArg star hpz
  have hpy : P*y = y := support_mul N y
  have hu' : z ≤ u • (1 : N.toStarSubalgebra) := by
    exact sub_le_iff_le_add.mpr (by rw [← add_smul]; exact hb)
  have hub : y ≤ u • (1 : N.toStarSubalgebra) := by
    have h := star_left_conjugate_le_conjugate hu' P
    rw [hp.isSelfAdjoint.star_eq, mul_assoc, hzp, hpy, mul_smul_comm, mul_one,
      smul_mul_assoc, hp.isIdempotentElem.eq] at h
    exact h.trans (smul_le_smul_of_nonneg_left hp.le_one hu)
  have hpx : P*x = y + t • P := by
    unfold z at hpz
    rw [mul_sub, mul_smul_comm, mul_one] at hpz
    exact sub_eq_iff_eq_add.mp hpz
  have hxp : x*P = y + t • P := by
    unfold z at hzp
    rw [sub_mul, smul_mul_assoc, one_mul] at hzp
    exact sub_eq_iff_eq_add.mp hzp
  have hlow : y + t • P ≤ x := by
    have h := star_left_conjugate_nonneg hx (1 - P)
    rw [hp.one_sub.isSelfAdjoint.star_eq, sub_mul, one_mul, hpx, mul_sub, mul_one,
      sub_mul, hxp, ← hxp, mul_assoc, hp.isIdempotentElem.eq, sub_self, sub_zero, hxp] at h
    exact sub_nonneg.mp h
  have hle : y ≤ x := (le_add_of_nonneg_right (smul_nonneg ht hp.nonneg)).trans hlow
  have hpq : P ≤ Q := leftSupport_mono (y : H →L[ℂ] H) (x : H →L[ℂ] H) hy hle
  have hqx : Q*x = x := support_mul N x
  have hxq : x*Q = x := by
    simpa only [star_mul, hx.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congrArg star hqx
  have hqy : Q*y = y := by
    rw [← hpy, ← mul_assoc, (hp.le_iff_mul_eq_right hq).mp hpq]
  have hyq : y*Q = y := by
    simpa only [star_mul, hy.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congrArg star hqy
  have hzy : z ≤ y := by
    nth_rw 1 [← CFC.posPart_sub_negPart z hz]
    exact sub_le_self _ (CFC.negPart_nonneg z)
  have h := star_left_conjugate_le_conjugate hzy Q
  unfold z at h
  rw [hq.isSelfAdjoint.star_eq, mul_sub, hqx, mul_smul_comm, mul_one, sub_mul,
    hxq, smul_mul_assoc, hq.isIdempotentElem.eq, hqy, hyq] at h
  exact ⟨hy, hub, hlow, sub_le_iff_le_add.mp h, hpq⟩

/-- Round up to multiples of the mesh width. The error is bounded by
one mesh width on the support, which makes the induction telescope. -/
theorem spectral_mesh (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x : N.toStarSubalgebra)
    (hx : 0 ≤ x) (hb : x ≤ ((n:ℝ)*t) • (1 : N.toStarSubalgebra)) :
    ∃ P : Fin n → N.toStarSubalgebra,
      (∀ i, IsStarProjection (P i)) ∧ (∀ i, P i ≤ support N x) ∧
      (∀ i j, i ≤ j → P j ≤ P i) ∧ x ≤ ∑ i, t • P i ∧
      (∑ i, t • P i) ≤ x + t • support N x := by
  induction n generalizing x with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_, ?_⟩
    · simpa using hb
    · simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
        add_nonneg hx (smul_nonneg ht (support_isProjection N x).nonneg)
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hb
    let y := (x - t • (1 : N.toStarSubalgebra))⁺
    obtain ⟨hy, hby, hlow, hupp, hpq⟩ := cut_step N hx ht (by positivity : 0 ≤ (n:ℝ)*t) hb
    obtain ⟨P, hp, he, hm, hl, hu⟩ := ih y hy hby
    let R : Fin (n+1) → N.toStarSubalgebra := Fin.cons (support N x) P
    have hR : ∑ i, t • R i = t • support N x + ∑ i, t • P i := by
      simp [Fin.sum_univ_succ, R]
    refine ⟨R, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact support_isProjection _ _
      | succ i => exact hp i
    · intro i
      cases i using Fin.cases with
      | zero => exact le_rfl
      | succ i => exact (he i).trans hpq
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact le_rfl
        | succ j => exact (he j).trans hpq
      | succ i =>
        cases j using Fin.cases with
        | zero => exact False.elim (not_le_of_gt (Fin.succ_pos i) hij)
        | succ j => exact hm i j (Fin.succ_le_succ_iff.mp hij)
    · rw [hR, add_comm]
      exact hupp.trans (add_le_add_left hl _)
    · rw [hR, add_comm]
      exact add_le_add_left (hu.trans hlow) _

end SynchronousBinary.Tsirelson.Weighted
