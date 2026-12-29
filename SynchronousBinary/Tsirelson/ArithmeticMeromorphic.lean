import SynchronousBinary.Tsirelson.ArithmeticLaurent
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! A meromorphic germ at infinity either agrees there with a rational
polynomial or satisfies the dilation obstruction. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter Topology

private theorem analytic_shift {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ ∀ᶠ z in 𝓝 0, g z = g 0 + z * h z := by
  have hs : AnalyticAt ℂ (fun z => g z - g 0) 0 := hg.sub analyticAt_const
  by_cases hz : ∀ᶠ z in 𝓝 0, g z - g 0 = 0
  · refine ⟨fun _ => 0,analyticAt_const,hz.mono fun z he => ?_⟩
    simpa using sub_eq_zero.mp he
  obtain ⟨r,h,hh,hne,he⟩ := hs.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
  simp only [sub_zero, smul_eq_mul] at he
  cases r with
  | zero =>
    have h0 := he.self_of_nhds
    simp at h0
    exact (hne h0.symm).elim
  | succ r =>
    refine ⟨fun z => z^r * h z,(analyticAt_id.pow _).mul hh,?_⟩
    filter_upwards [he] with z hz
    rw [sub_eq_iff_eq_add.mp hz,pow_succ]
    ring

private theorem inv_limit : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)

/-- Polynomial part of a germ with pole order bounded by d. -/
private theorem analytic_part (d : ℕ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    ∃ (c : ℕ → ℂ) (h : ℂ → ℂ), AnalyticAt ℂ h 0 ∧
      ∀ᶠ n : ℕ in atTop, (n : ℂ)^d * g (n : ℂ)⁻¹ =
        (∑ j ∈ Finset.range (d+1), c j * (n : ℂ)^j) + (n : ℂ)⁻¹ * h (n : ℂ)⁻¹ := by
  induction d generalizing g with
  | zero =>
    obtain ⟨h,hh,he⟩ := analytic_shift hg
    refine ⟨fun _ => g 0,h,hh,?_⟩
    filter_upwards [inv_limit.eventually he] with n hn
    simpa using hn
  | succ d ih =>
    obtain ⟨u,hu,he⟩ := analytic_shift hg
    obtain ⟨c,h,hh,hs⟩ := ih hu
    refine ⟨fun j => if j = d+1 then g 0 else c j,h,hh,?_⟩
    filter_upwards [inv_limit.eventually he,hs,eventually_gt_atTop 0] with n hn hs' hn'
    have heq : (∑ j ∈ Finset.range (d+1), (if j = d+1 then g 0 else c j) * (n : ℂ)^j) =
        ∑ j ∈ Finset.range (d+1), c j * (n : ℂ)^j := by
      exact Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.mem_range.mp hj).ne]
    rw [Finset.sum_range_succ,heq,if_pos rfl,hn,pow_succ]
    have hn'' : (n : ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
    calc
      _ = g 0 * ((n : ℂ)^d * n) + (n : ℂ)^d * u (n : ℂ)⁻¹ := by field_simp
      _ = _ := by rw [hs']; ring

private theorem analytic_tail {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0)
    (hne : ¬ ∀ᶠ z in 𝓝 0, h z = 0) :
    LaurentTail (fun n : ℕ => (n : ℂ)⁻¹ * h (n : ℂ)⁻¹) := by
  obtain ⟨r,u,hu,hu',he⟩ := hh.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  refine ⟨r+1,u 0,Nat.succ_pos _,hu', (hu.continuousAt.tendsto.comp inv_limit).congr' ?_⟩
  filter_upwards [inv_limit.eventually he, eventually_gt_atTop 0] with n hn hn'
  have hn'' : (n : ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
  simp only [Function.comp_apply, hn,sub_zero,smul_eq_mul,pow_succ,inv_pow]
  field_simp

/-- Representation by a meromorphic germ at the reciprocal origin. -/
def MeromorphicInfinity (F : ℕ → ℂ) : Prop :=
  ∃ f : ℂ → ℂ, MeromorphicAt f 0 ∧ ∀ᶠ n : ℕ in atTop, F n = f (n : ℂ)⁻¹

def RationalPolynomialInfinity (F : ℕ → ℂ) : Prop :=
  ∃ p : Polynomial ℚ, ∀ᶠ n : ℕ in atTop, F n = ((p.eval (n : ℚ) : ℚ) : ℂ)

private theorem rational_of_not_nonrational {x : ℂ} (h : ¬ nonrational x) :
    ∃ q : ℚ, x = q := by
  unfold nonrational at h
  push Not at h
  obtain ⟨m,hm,⟨p,hp⟩⟩ := h
  refine ⟨(p : ℚ) / m,?_⟩
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,eq_div_iff (Int.cast_ne_zero.mpr hm),
    mul_comm,hp]

theorem MeromorphicInfinity.dichotomy {F : ℕ → ℂ} (hF : MeromorphicInfinity F) :
    RationalPolynomialInfinity F ∨ LaurentObstruction F := by
  obtain ⟨f,⟨d,hd⟩,hf⟩ := hF
  simp only [sub_zero, smul_eq_mul] at hd
  obtain ⟨c,h,hh,hs⟩ := analytic_part d hd
  let s := Finset.range (d+1)
  have he : ∀ᶠ n : ℕ in atTop, F n =
      (∑ j ∈ s, c j * (n : ℂ)^j) + (n : ℂ)⁻¹ * h (n : ℂ)⁻¹ := by
    filter_upwards [hs,hf,eventually_gt_atTop 0] with n hn hf' hn'
    rw [← hn,hf',inv_pow]
    have hn'' : (n : ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
    field_simp
  by_cases hz : ∀ᶠ z in 𝓝 0, h z = 0
  · have hp : ∀ᶠ n : ℕ in atTop, F n = ∑ j ∈ s, c j * (n : ℂ)^j := by
      filter_upwards [he,inv_limit.eventually hz] with n hn hz'
      rw [hn,hz',mul_zero,add_zero]
    by_cases hc : ∃ j ∈ s, nonrational (c j)
    · obtain ⟨j,hj,hc⟩ := hc
      refine .inr ⟨s.erase j,c,fun n => c j * (n : ℂ)^j,
        .inr ⟨j,c j,Finset.notMem_erase _ _,hc,fun _ => rfl⟩,?_⟩
      filter_upwards [hp] with n hn
      rw [hn, Finset.sum_erase_eq_sub hj, sub_add_cancel]
    have hq (j : ℕ) : ∃ q : ℚ, j ∈ s → c j = q := by
      by_cases hj : j ∈ s
      · obtain ⟨q,hq⟩ := rational_of_not_nonrational (show ¬ nonrational (c j) from
          fun h => hc ⟨j,hj,h⟩)
        exact ⟨q,fun _ => hq⟩
      exact ⟨0,fun h => (hj h).elim⟩
    choose q hq using hq
    refine .inl ⟨∑ j ∈ s, Polynomial.C (q j) * Polynomial.X^j,?_⟩
    filter_upwards [hp] with n hn
    rw [hn, ← Polynomial.coe_evalRingHom, map_sum, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp [hq j hj]
  exact .inr ⟨s,c,_,.inl (analytic_tail hh hz),he⟩

end SynchronousBinary.Tsirelson.Word
