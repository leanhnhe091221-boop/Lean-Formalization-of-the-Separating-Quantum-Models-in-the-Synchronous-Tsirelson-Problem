import SynchronousBinary.NormalTracialMomentDefinitions
import SynchronousBinary.VonNeumannCStarOrder
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Real.Irrational

/-! The obstruction to exact realization used in the first strict inclusion of Theorem 1.1.
A faithful trace detects scalar sums via the variance.  Taking the ordinary trace of
the left multiplication representation then forces the scalar to be rational.
This works even for direct sums carrying arbitrary, possibly irrational trace weights. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped ComplexOrder
noncomputable section
namespace SynchronousBinary.Tsirelson

theorem no_irrational_sum_of_idempotents {A : Type*} [Ring A] [Algebra ℂ A]
    [Nontrivial A] [FiniteDimensional ℂ A] {ι : Type*} [Fintype ι] (P : ι → A)
    (hp : ∀ i, IsIdempotentElem (P i)) {a : ℝ} (ha : Irrational a) :
    ∑ i, P i ≠ (a : ℂ) • (1 : A) := by
  intro h
  let L := Algebra.lmul ℂ A
  let r (i : ι) := Module.finrank ℂ (LinearMap.range (L (P i)))
  have ht (i : ι) : LinearMap.trace ℂ A (L (P i)) = (r i : ℂ) :=
    (LinearMap.IsIdempotentElem.isProj_range _ ((hp i).map L)).trace
  have hs : ((∑ i, r i : ℕ) : ℂ) = (a : ℂ) * (Module.finrank ℂ A : ℂ) := by
    have he := congrArg (fun x => LinearMap.trace ℂ A (L x)) h
    simp only [map_sum, ht, map_smul, map_one, LinearMap.trace_one, smul_eq_mul] at he
    rw [Nat.cast_sum]
    exact he
  have hn : Module.finrank ℂ A ≠ 0 := Module.finrank_pos.ne'
  apply ha.mul_natCast hn
  refine ⟨((∑ i, r i : ℕ) : ℚ), ?_⟩
  rw [Rat.cast_natCast]
  exact_mod_cast hs

theorem scalar_sum_of_variance_zero {ι : Type} [Fintype ι] {m : Moments ι}
    (R : NormalTracialRealization m) {a : ℝ}
    (hdiag : ∑ i, m i i = a) (hsum : ∑ i, ∑ j, m i j = a ^ 2) :
    ∑ i, R.projections i = (a : ℂ) • (1 : R.algebra.toStarSubalgebra) := by
  let S := ∑ i, R.projections i
  have hs : star S = S := by
    simp only [S, star_sum, fun i => (R.isProjection i).isSelfAdjoint.star_eq]
  have hs₁ : (R.trace S).re = a := by
    rw [← hdiag]
    simp only [S, map_sum, Complex.re_sum, R.moments,
      fun i => (R.isProjection i).isIdempotentElem.eq]
  have hs₂ : (R.trace (S * S)).re = a ^ 2 := by
    rw [← hsum]
    simp only [S, Finset.sum_mul_sum, map_sum, Complex.re_sum, R.moments]
  apply sub_eq_zero.mp
  apply R.faithful
  apply Complex.ext
  · change (R.trace (star (S - (a : ℂ) • 1) * (S - (a : ℂ) • 1))).re = 0
    rw [star_sub, hs, star_smul, Complex.star_def, Complex.conj_ofReal, star_one]
    simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      map_sub, map_smul, R.normalized, smul_eq_mul, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, hs₁, hs₂]
    ring
  · exact (Complex.nonneg_iff.mp (R.trace.map_nonneg (star_mul_self_nonneg _))).2.symm

theorem no_finite_irrational {m : Moments (Fin 5)} {a : ℝ}
    (h : m ∈ finiteNormalTracialMomentSet (Fin 5)) (hdiag : ∑ i, m i i = a)
    (hsum : ∑ i, ∑ j, m i j = a ^ 2) (ha : Irrational a) : False := by
  obtain ⟨R, hfd⟩ := h
  let _ : Nontrivial R.algebra.toStarSubalgebra := by
    refine ⟨1, 0, fun he => one_ne_zero (α := ℂ) ?_⟩
    exact R.normalized.symm.trans ((congrArg R.trace he).trans (map_zero R.trace))
  exact no_irrational_sum_of_idempotents R.projections
    (fun i => (R.isProjection i).isIdempotentElem) ha
    (scalar_sum_of_variance_zero R hdiag hsum)

end SynchronousBinary.Tsirelson
