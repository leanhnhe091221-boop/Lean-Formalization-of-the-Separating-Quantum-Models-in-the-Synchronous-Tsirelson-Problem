import SynchronousBinary.Tsirelson.Definitions
import SynchronousBinary.Tsirelson.NonclosureFinite
import SynchronousBinary.NormalTracialMomentModels
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Tactic.LinearCombination

/-! Section 3.6. Selection of an extreme point on a scalar-sum face.
For the face argument, positivity of the variance bounds the deviation
of the sum of the marginals. No finite-dimensional hypothesis is needed. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The variance inequality for the sum of the projections. -/
theorem projection_sum_variance {n : ℕ} {m : Moments (Fin n)} (hm : m ∈ D n) :
    (∑ i, m i i) ^ 2 ≤ ∑ i, ∑ j, m i j := by
  obtain ⟨R⟩ := hm
  let a := ∑ i, m i i
  let S := ∑ i, R.projections i
  have hs : star S = S := by
    simp only [S, star_sum, fun i => (R.isProjection i).isSelfAdjoint.star_eq]
  have hs₁ : (R.trace S).re = a := by
    simp only [a, S, map_sum, Complex.re_sum, R.moments,
      fun i => (R.isProjection i).isIdempotentElem.eq]
  have hs₂ : (R.trace (S * S)).re = ∑ i, ∑ j, m i j := by
    simp only [S, Finset.sum_mul_sum, map_sum, Complex.re_sum, R.moments]
  let X := S - (a : ℂ) • 1
  have hp : 0 ≤ (R.trace (star X * X)).re :=
    (Complex.nonneg_iff.mp (R.trace.map_nonneg (star_mul_self_nonneg _))).1
  unfold X at hp
  rw [star_sub, hs, star_smul, Complex.star_def, Complex.conj_ofReal, star_one] at hp
  simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    map_sub, map_smul, R.normalized, smul_eq_mul, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, hs₁, hs₂] at hp
  change a ^ 2 ≤ _
  linarith only [hp]

namespace ScalarFace

private def loss (a : ℝ) (m : Moments (Fin 4)) : ℝ :=
  (∑ i, ∑ j, m i j) - 2 * a * (∑ i, m i i) + a ^ 2

private lemma loss_bound {a : ℝ} {m : Moments (Fin 4)} (hm : m ∈ D 4) :
    ((∑ i, m i i) - a) ^ 2 ≤ loss a m := by
  unfold loss
  linarith only [projection_sum_variance hm]

private lemma loss_nonneg {a : ℝ} {m : Moments (Fin 4)} (hm : m ∈ D 4) :
    0 ≤ loss a m :=
  le_trans (sq_nonneg _) (loss_bound hm)

private lemma loss_zero {a : ℝ} {m : Moments (Fin 4)} (hm : m ∈ D 4)
    (he : loss a m = 0) :
    (∑ i, m i i) = a ∧ (∑ i, ∑ j, m i j) = a ^ 2 := by
  have hb := loss_bound (a := a) hm
  have hd : (∑ i, m i i) = a := by
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hb.trans he.le) (sq_nonneg _)))
  unfold loss at he
  rw [hd] at he
  exact ⟨hd, by linarith only [he]⟩

private lemma loss_affine (a : ℝ) (m p : Moments (Fin 4)) {u v : ℝ}
    (huv : u + v = 1) :
    loss a (u • m + v • p) = u * loss a m + v * loss a p := by
  simp only [loss, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  linear_combination -(a ^ 2) * huv

private lemma endpoint {r s t u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u + v = 1) (he : u * r + v * s = t)
    (hb : (r ≤ t ∧ s ≤ t) ∨ (t ≤ r ∧ t ≤ s)) : r = t := by
  apply mul_left_cancel₀ hu.ne'
  have hm : u * r + v * s = u * t + v * t := by rw [← add_mul, huv, one_mul, he]
  rcases hb with ⟨hr,hs⟩ | ⟨hr,hs⟩
  · exact le_antisymm (mul_le_mul_of_nonneg_left hr hu.le)
      (by linarith only [hm, mul_le_mul_of_nonneg_left hs hv.le])
  · exact le_antisymm (by linarith only [hm, mul_le_mul_of_nonneg_left hs hv.le])
      (mul_le_mul_of_nonneg_left hr hu.le)

end ScalarFace
open ScalarFace

/-- A nonempty scalar-sum face admits an extreme point with the prescribed
marginals whenever each marginal attains a one-sided bound there. -/
theorem extreme_scalar_face {a : ℝ} {t : Fin 4 → ℝ}
    (hne : ∃ m ∈ D 4, (∀ i, m i i = t i) ∧ (∑ i, ∑ j, m i j) = a^2)
    (hs : ∑ i, t i = a)
    (he : ∀ i, (∀ m ∈ D 4, (∑ j, m j j) = a → (∑ j, ∑ k, m j k) = a^2 → m i i ≤ t i) ∨
      (∀ m ∈ D 4, (∑ j, m j j) = a → (∑ j, ∑ k, m j k) = a^2 → t i ≤ m i i)) :
    ∃ m ∈ (D 4).extremePoints ℝ, (∀ i, m i i = t i) ∧ (∑ i, ∑ j, m i j) = a^2 := by
  let F := D 4 ∩ {m : Moments (Fin 4) | (fun i => m i i) = t} ∩
    {m | (∑ i, ∑ j, m i j) = a^2}
  have hFc : IsCompact F := by
    apply IsCompact.inter_right
    · apply IsCompact.inter_right
      · exact normal_tracial_moments_compact_convex.1
      · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  have hFn : F.Nonempty := by
    obtain ⟨m, hm, hd, hq⟩ := hne
    exact ⟨m, ⟨hm, funext hd⟩, hq⟩
  have hf : IsExtreme ℝ (D 4) F := by
    refine ⟨fun _ h => h.1.1, ?_⟩
    rintro x hx y hy m ⟨⟨_,hd⟩,hq⟩ ⟨u,v,hu,hv,huv,hm⟩
    have hd' (i : Fin 4) : m i i = t i := congrFun hd i
    have hl : u * loss a x + v * loss a y = 0 := by
      rw [← loss_affine a x y huv, hm]
      change (∑ i, ∑ j, m i j) = a^2 at hq
      simp only [loss, hd', hq, hs]
      ring
    have hxl : u * loss a x = 0 := by
      linarith only [hl, mul_nonneg hu.le (loss_nonneg (a := a) hx),
        mul_nonneg hv.le (loss_nonneg (a := a) hy)]
    have hyl : v * loss a y = 0 := by linarith only [hl, hxl]
    obtain ⟨hxd,hxq⟩ := loss_zero hx ((mul_eq_zero.mp hxl).resolve_left hu.ne')
    obtain ⟨hyd,hyq⟩ := loss_zero hy ((mul_eq_zero.mp hyl).resolve_left hv.ne')
    refine ⟨⟨hx, funext fun i => ?_⟩, hxq⟩
    have heq : u * x i i + v * y i i = t i := by
      rw [← hd' i, ← hm]
      rfl
    apply endpoint hu hv huv heq
    rcases he i with h | h
    · exact Or.inl ⟨h x hx hxd hxq, h y hy hyd hyq⟩
    · exact Or.inr ⟨h x hx hxd hxq, h y hy hyd hyq⟩
  obtain ⟨m, hm⟩ := hFc.extremePoints_nonempty hFn
  exact ⟨m, hf.extremePoints_subset_extremePoints hm, congrFun hm.1.1.2, hm.1.2⟩

end SynchronousBinary.Tsirelson
