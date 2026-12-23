import SynchronousBinary.Four.Exact.Blocks
import Mathlib.Analysis.Matrix.Order

/-!
# Equal coefficients in Section 4.2

For the introductory special case, the sum is scalar by irreducibility.
We prove the stability criterion directly by a trace inequality. This
also covers the case of zero slope without dividing by that slope.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Module LinearMap
open scoped ComplexOrder

section Scalar
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

lemma weighted_one (P : Fin 4 → End ℂ V) (i : Fin 4) :
    weighted (complexWeights 1) P i = (∑ j, P j) - P i := by
  have h : complexWeights 1 = 1 := by ext j; simp [complexWeights]
  rw [h, weighted, eq_sub_iff_add_eq]
  calc
    _ = (∑ j, FourGraded.sixWeights (1 : Fin 6 → ℂ) i j • P j) +
        (∑ j, if i = j then P j else 0) := by rw [Fintype.sum_ite_eq]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [weights_one]; split <;> simp

theorem stationary_one_iff (P : Fin 4 → End ℂ V) :
    Stationary P 1 ↔ ∀ i, Commute (P i) (∑ j, P j) := by
  simp only [Stationary, weighted_one]
  exact ⟨fun h i => by simpa using (h i).add_right (Commute.refl (P i)),
    fun h i => (h i).sub_right (Commute.refl _)⟩

variable [FiniteDimensional ℂ V] [Nontrivial V] {P : Fin 4 → End ℂ V}

lemma Irreducible.commutant_scalar (hir : Irreducible P) (A : End ℂ V)
    (h : ∀ i, Commute (P i) A) : ∃ c : ℂ, A = c • (1 : End ℂ V) := by
  obtain ⟨c,hc⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A
  have hev := Module.End.hasEigenvalue_iff_mem_spectrum.mpr hc
  have hi : Invariant P (A.eigenspace c) := by
    intro i x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have he : A (P i x) = P i (A x) := LinearMap.congr_fun (h i).symm.eq x
    rw [he,hx,map_smul]
  have ht := (hir _ hi).resolve_left (Module.End.hasEigenvalue_iff.mp hev)
  refine ⟨c, LinearMap.ext fun x => ?_⟩
  exact Module.End.mem_eigenspace_iff.mp (show x ∈ A.eigenspace c by rw [ht]; trivial)

/-- The scalar is the slope, since each idempotent has trace equal to its rank. -/
theorem sum_eq_slope (hp : ∀ i, IsIdempotentElem (P i))
    (hir : Irreducible P) (h : Stationary P 1) :
    (∑ i, P i) = (slope (ranges P) : ℂ) • (1 : End ℂ V) := by
  obtain ⟨c,hc⟩ := hir.commutant_scalar _ ((stationary_one_iff P).mp h)
  have ht := congrArg (LinearMap.trace ℂ V) hc
  rw [map_sum, map_smul, smul_eq_mul, LinearMap.trace_one] at ht
  have he : c = (slope (ranges P) : ℂ) := by
    rw [slope, Complex.ofReal_div, dimC, Complex.ofReal_natCast]
    apply (eq_div_iff (Nat.cast_ne_zero.mpr (finrank_pos (R := ℂ) (M := V)).ne')).mpr
    rw [← ht, mass, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [(LinearMap.IsIdempotentElem.isProj_range _ (hp i)).trace, dimC, Complex.ofReal_natCast]
      rfl
  rwa [← he]

/-- If the scalar is zero, every idempotent is zero and only dimension one
is compatible with irreducibility. -/
lemma zero_sum_irreducible (hp : ∀ i, IsIdempotentElem (P i))
    (hir : Irreducible P) (h : ∑ i, P i = 0) :
    (∀ i, P i = 0) ∧ finrank ℂ V = 1 := by
  have hm : ∑ i, dimC (range (P i)) = 0 := by
    simp_rw [fun i => (trace_rank (hp i)).symm]
    rw [← Complex.re_sum, ← map_sum, h, map_zero, Complex.zero_re]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => dimC_nonneg (range (P i)))).mp hm
  have hall (i) : P i = 0 := by
    apply range_eq_bot.mp
    by_contra hn
    exact (dimC_pos hn).ne' (hz i (Finset.mem_univ _))
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have hi : Invariant P (ℂ ∙ v) := by intro i x _; simp [hall]
  have ht := (hir _ hi).resolve_left (mt Submodule.span_singleton_eq_bot.mp hv)
  have hd := finrank_span_singleton (K := ℂ) hv
  have he := congrArg (fun Y : Submodule ℂ V => finrank ℂ Y) ht
  exact ⟨hall, by simpa using he.symm.trans hd⟩

end Scalar

section Projections
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

def ortho (Y : Submodule ℂ H) : End ℂ H := Y.starProjection.toLinearMap

lemma ortho_projection (Y : Submodule ℂ H) : IsStarProjection (ortho Y) := by
  constructor
  · exact congrArg ContinuousLinearMap.toLinearMap Y.isIdempotentElem_starProjection.eq
  · exact (isSymmetric_iff_isSelfAdjoint _).mp Y.inner_starProjection_left_eq_right

lemma ortho_trace (Y : Submodule ℂ H) :
    (LinearMap.trace ℂ H (ortho Y)).re = dimC Y := by
  rw [trace_rank (ortho_projection Y).isIdempotentElem, ortho, Submodule.range_starProjection]

private lemma trace_square (A : End ℂ H) :
    0 ≤ (LinearMap.trace ℂ H (star A * A)).re ∧
    ((LinearMap.trace ℂ H (star A * A)).re = 0 → A = 0) := by
  let b := stdOrthonormalBasis ℂ H
  let e := LinearMap.toMatrixOrthonormal b
  have ht : LinearMap.trace ℂ H (star A * A) = ((e A).conjTranspose * e A).trace := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
    change (e (star A * A)).trace = _
    rw [map_mul,map_star]
    rfl
  rw [ht]
  have hp := Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (e A)).trace_nonneg
  refine ⟨hp.1, fun hz => e.injective ?_⟩
  rw [map_zero]
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext hz hp.2.symm)

/-- The gap between the compression trace and the intersection dimension
is the squared Hilbert-Schmidt norm of the difference of two maps. -/
lemma trace_intersection {p : End ℂ H} (hp : IsStarProjection p) (Y : Submodule ℂ H) :
    dimC (range p ⊓ Y : Submodule ℂ H) ≤ (LinearMap.trace ℂ H (p * ortho Y)).re ∧
    (dimC (range p ⊓ Y : Submodule ℂ H) = (LinearMap.trace ℂ H (p * ortho Y)).re →
      ∀ x, x ∈ Y → p x ∈ Y) := by
  let Z := range p ⊓ Y
  let q := ortho Y
  let r := ortho Z
  have hq : IsStarProjection q := ortho_projection _
  have hr : IsStarProjection r := ortho_projection _
  have hpr : p * r = r := LinearMap.ext fun x =>
    fixed_in_range hp.isIdempotentElem (Z.starProjection_apply_mem x).1
  have hqr : q * r = r := LinearMap.ext fun x =>
    Submodule.starProjection_eq_self_iff.mpr (Z.starProjection_apply_mem x).2
  have hrp : r * p = r := by
    simpa only [star_mul, hp.isSelfAdjoint.star_eq, hr.isSelfAdjoint.star_eq] using
      congrArg star hpr
  have hrq : r * q = r := by
    simpa only [star_mul, hq.isSelfAdjoint.star_eq, hr.isSelfAdjoint.star_eq] using
      congrArg star hqr
  have hsq : star (p * q - r) * (p * q - r) = q * p * q - r := by
    rw [star_sub, star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq,
      hr.isSelfAdjoint.star_eq, sub_mul, mul_sub, mul_sub, ← mul_assoc r p, hrp, hrq,
      hr.isIdempotentElem.eq, sub_self, sub_zero, mul_assoc q p r, hpr, hqr,
      ← mul_assoc (q * p), mul_assoc q p p, hp.isIdempotentElem.eq]
  have ht := trace_square (p * q - r)
  rw [hsq, map_sub, LinearMap.trace_mul_cycle, hq.isIdempotentElem.eq,
    LinearMap.trace_mul_comm ℂ q p, Complex.sub_re, show (LinearMap.trace ℂ H r).re = dimC Z
      from ortho_trace Z] at ht
  refine ⟨sub_nonneg.mp ht.1, fun he x hx => ?_⟩
  have hprod := sub_eq_zero.mp (ht.2 (sub_eq_zero.mpr he.symm))
  have hfix : q x = x := Submodule.starProjection_eq_self_iff.mpr hx
  have heq : p (q x) = r x := LinearMap.congr_fun hprod x
  rw [hfix] at heq
  rw [heq]
  exact (Z.starProjection_apply_mem x).2

variable {P : Fin 4 → End ℂ H} [Nontrivial H]

/-- The equal-weight stability criterion from the start of Section 4.2.
The argument works for any slope, including zero and two. -/
theorem stationary_one_stable (hp : ∀ i, IsStarProjection (P i))
    (hir : Irreducible P) (h : Stationary P 1) : Stable (ranges P) := by
  have he := sum_eq_slope (fun i => (hp i).isIdempotentElem) hir h
  refine ⟨by unfold dimC; exact_mod_cast (finrank_pos (R := ℂ) (M := H)), ?_⟩
  intro Y hb ht
  have hs : (∑ i, (LinearMap.trace ℂ H (P i * ortho Y)).re) = slope (ranges P) * dimC Y := by
    rw [← Complex.re_sum, ← map_sum, ← Finset.sum_mul, he, smul_mul_assoc, one_mul,
      map_smul, smul_eq_mul, Complex.re_ofReal_mul, ortho_trace]
  have hle (i) (_ : i ∈ Finset.univ) :
      dimC (range (P i) ⊓ Y : Submodule ℂ H) ≤ (LinearMap.trace ℂ H (P i * ortho Y)).re :=
    (trace_intersection (hp i) Y).1
  rw [← hs]
  refine lt_of_le_of_ne (Finset.sum_le_sum hle) (fun heq => ?_)
  have hall := (Finset.sum_eq_sum_iff_of_le hle).mp heq
  have hi : Invariant P Y :=
    fun i => (trace_intersection (hp i) Y).2 (hall i (Finset.mem_univ i))
  exact ht ((hir Y hi).resolve_left hb)

end Projections

end SynchronousBinary.FourExact
