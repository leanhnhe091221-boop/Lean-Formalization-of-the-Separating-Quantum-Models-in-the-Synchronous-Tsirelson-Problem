import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! The scalar approximation behind the positive-part tests in the tangent
argument. A single spline approximates the convex function on an entire interval.
Nonnegativity of every hinge coefficient is part of the conclusion. -/
noncomputable section
namespace SynchronousBinary.Six
open Set

inductive HingeSum : (ℝ → ℝ) → Prop
  | affine (a b : ℝ) : HingeSum (fun x => a+b*x)
  | add {g : ℝ → ℝ} (h : HingeSum g) (a c : ℝ) (hc : 0 ≤ c) :
      HingeSum (fun x => g x + c*max (x-a) 0)

theorem HingeSum.continuous {g : ℝ → ℝ} (hg : HingeSum g) : Continuous g := by
  induction hg <;> fun_prop

private def knot (a h : ℝ) (n : ℕ) := a + n*h
private def slopeAt (f : ℝ → ℝ) (a h : ℝ) (n : ℕ) := (f (knot a h (n+1)) - f (knot a h n))/h

private theorem knot_step (a h : ℝ) (n : ℕ) : knot a h (n+1) = knot a h n + h := by
  simp only [knot, Nat.cast_add, Nat.cast_one]; ring

private theorem knot_mono (a : ℝ) {h : ℝ} (hh : 0 ≤ h) : Monotone (knot a h) :=
  fun _ _ hij => add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hh) _

private def spline (f : ℝ → ℝ) (a h : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => (f a-slopeAt f a h 0*a)+slopeAt f a h 0*x
  | n+1 => fun x => spline f a h n x + (slopeAt f a h (n+1)-slopeAt f a h n)*max (x-knot a h (n+1)) 0

private theorem spline_hinges {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (a : ℝ) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    HingeSum (spline f a h n) := by
  induction n with
  | zero => exact .affine _ _
  | succ n ih =>
    apply ih.add
    apply sub_nonneg.mpr
    have step (m : ℕ) : knot a h m < knot a h (m+1) := by rw [knot_step]; linarith
    have hs := hf.slope_mono_adjacent (mem_univ _) (mem_univ _) (step n) (step (n+1))
    simpa only [slopeAt, show knot a h (n+1)-knot a h n = h by rw [knot_step]; ring,
      show knot a h (n+1+1)-knot a h (n+1) = h by rw [knot_step a h (n+1)]; ring] using hs

private theorem spline_tail (f : ℝ → ℝ) (a : ℝ) {h : ℝ} (hh : 0 < h) (n : ℕ) (x : ℝ)
    (hx : knot a h n ≤ x) : spline f a h n x = f (knot a h n) + slopeAt f a h n*(x-knot a h n) := by
  induction n with
  | zero => simp [spline, knot]; ring
  | succ n ih =>
    simp only [spline]
    rw [ih ((knot_mono a hh.le (Nat.le_succ n)).trans hx), max_eq_left (sub_nonneg.mpr hx)]
    have step : slopeAt f a h n*(knot a h (n+1)-knot a h n) = f (knot a h (n+1))-f (knot a h n) := by
      rw [show knot a h (n+1)-knot a h n = h by rw [knot_step]; ring, slopeAt, div_mul_cancel₀ _ hh.ne']
    linarith only [step]

private theorem spline_cell (f : ℝ → ℝ) (a : ℝ) {h : ℝ} (hh : 0 < h) (n k : ℕ) (hk : k ≤ n)
    (x : ℝ) (hx : x ∈ Icc (knot a h k) (knot a h (k+1))) :
    spline f a h n x = f (knot a h k)+slopeAt f a h k*(x-knot a h k) := by
  induction n with
  | zero =>
    obtain rfl : k=0 := by omega
    exact spline_tail f a hh 0 x hx.1
  | succ n ih =>
    rcases hk.lt_or_eq with hlt | rfl
    · simp only [spline]
      rw [max_eq_right (sub_nonpos.mpr (hx.2.trans (knot_mono a hh.le (Nat.succ_le_succ (Nat.le_of_lt_succ hlt))))), mul_zero, add_zero]
      exact ih (by omega)
    · exact spline_tail f a hh _ x hx.1

private theorem cover_cells (a : ℝ) {h : ℝ} (n : ℕ) (x : ℝ) (hl : a ≤ x) (hr : x ≤ knot a h (n+1)) :
    ∃ k ≤ n, x ∈ Icc (knot a h k) (knot a h (k+1)) := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simpa [knot] using hl, hr⟩
  | succ n ih =>
    by_cases hx : x ≤ knot a h (n+1)
    · obtain ⟨i, hi, hg⟩ := ih hx; exact ⟨i, by omega, hg⟩
    · exact ⟨n+1, le_rfl, (not_le.mp hx).le, hr⟩

/-- Uniform approximation by an affine function plus finitely many nonnegative
multiples of positive parts. No bound on the curvature of `f` is assumed. -/
theorem exists_hinge_approximation {f : ℝ → ℝ} (hf : Continuous f) (hconv : ConvexOn ℝ univ f)
    (a b : ℝ) (hab : a < b) (ε : ℝ) (hε : 0 < ε) : ∃ g, HingeSum g ∧
      ∀ x ∈ Icc a b, |g x - f x| ≤ ε := by
  obtain ⟨δ, hδ, mod⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn : UniformContinuousOn f (Icc a b)) ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/δ)
  let h := (b-a)/((n:ℝ)+1)
  have hn' : 0 < (n:ℝ)+1 := by positivity
  have hpos : 0 < h := div_pos (sub_pos.mpr hab) hn'
  have hδ' : h ≤ δ := by
    apply (div_le_iff₀ hn').mpr
    have := (div_lt_iff₀ hδ).mp hn
    nlinarith
  have fin : knot a h (n+1) = b := by
    simp only [knot, Nat.cast_add, Nat.cast_one, h]; field_simp; ring
  refine ⟨spline f a h n, spline_hinges hconv a hpos n, ?_⟩
  intro x hx
  obtain ⟨k, hk, hkx⟩ := cover_cells a n x hx.1 (fin ▸ hx.2)
  let l := knot a h k
  let r := knot a h (k+1)
  have eql : r = l+h := knot_step ..
  have hl : a ≤ l := by simpa only [l, knot, Nat.cast_zero, zero_mul, add_zero] using knot_mono a hpos.le (Nat.zero_le k)
  have hr : r ≤ b := fin ▸ knot_mono a hpos.le (Nat.succ_le_succ hk)
  change l ≤ x ∧ x ≤ r at hkx
  have ll := mod l ⟨hl, hkx.1.trans hx.2⟩ x hx (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hkx.1)]; linarith [hkx.2])
  have rr := mod r ⟨hx.1.trans hkx.2, hr⟩ x hx (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hkx.2)]; linarith [hkx.1])
  rw [Real.dist_eq, abs_le] at ll rr
  let t := (x-l)/h
  have t₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hkx.1) hpos.le
  have t₁ : t ≤ 1 := (div_le_one hpos).mpr (by linarith [hkx.2])
  have interp : spline f a h n x = (1-t)*f l+t*f r := by
    rw [spline_cell f a hpos n k hk x hkx]
    change f l + ((f r-f l)/h)*(x-l) = _
    dsimp only [t]; ring
  rw [interp, abs_le]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left ll.1 (sub_nonneg.mpr t₁), mul_le_mul_of_nonneg_left rr.1 t₀]
  · nlinarith only [mul_le_mul_of_nonneg_left ll.2 (sub_nonneg.mpr t₁), mul_le_mul_of_nonneg_left rr.2 t₀]

end SynchronousBinary.Six
