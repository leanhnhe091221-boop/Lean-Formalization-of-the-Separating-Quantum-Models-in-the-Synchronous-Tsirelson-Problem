import SynchronousBinary.Tsirelson.Embedding
import SynchronousBinary.MatrixMomentConvexity
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Section 17. A trial in an arbitrary corner can be pasted with a
full-matrix trial on the complementary projection. The input corner need
not be central. We keep the traces of the two blocks separate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace SynchronousBinary.Tsirelson.CentralCut
open Matrix MatrixAnalysis Amplify

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable {d k : ℕ}

def kron (X : CMatrix d) (P : Block k A) :=
  kroneckerMapBilinear (LinearMap.lsmul ℂ A) X P

omit [StarRing A] [StarModule ℂ A] in
theorem kron_mul (X Y : CMatrix d) (P Q : Block k A) :
    kron X P * kron Y Q = kron (X * Y) (P * Q) := by
  exact (kroneckerMapBilinear_mul_mul (LinearMap.lsmul ℂ A)
    (fun a b x y => (smul_mul_smul_comm a x b y).symm) X Y P Q).symm

theorem kron_star (X : CMatrix d) (P : Block k A) :
    star (kron X P) = kron (star X) (star P) := by
  apply Matrix.ext
  intro i j
  simp only [kron, kroneckerMapBilinear_apply_apply, Matrix.star_apply,
    kroneckerMap_apply, LinearMap.lsmul_apply, star_smul]

omit [StarRing A] [StarModule ℂ A] in
theorem kron_trace (X : CMatrix d) (P : Block k A) :
    (kron X P).trace = X.trace • P.trace :=
  trace_kroneckerMapBilinear (LinearMap.lsmul ℂ A) X P

/-- Paste a matrix over the corner E with an ordinary matrix on its complement. -/
def paste (E P : Block k A) (X : CMatrix d) :=
  kron (1 : CMatrix d) P + kron X (1-E)

theorem paste_mul {E P Q : Block k A} (he : IsStarProjection E)
    (hp : P * E = P) (hq : E * Q = Q) (X Y : CMatrix d) :
    paste E P X * paste E Q Y = paste E (P * Q) (X * Y) := by
  have hz (Z : CMatrix d) : kron Z (0 : Block k A) = 0 := map_zero _
  unfold paste
  rw [add_mul, mul_add, mul_add, kron_mul, kron_mul, kron_mul, kron_mul,
    he.one_sub.isIdempotentElem.eq, mul_sub P, sub_mul _ _ Q, hp, hq]
  simp only [mul_one, one_mul, sub_self, hz, add_zero, zero_add]

theorem paste_projection {E P : Block k A} {X : CMatrix d}
    (he : IsStarProjection E) (hp : IsStarProjection P) (hx : IsStarProjection X)
    (hpe : P * E = P) (hep : E * P = P) : IsStarProjection (paste E P X) := by
  apply isStarProjection_iff'.mpr
  constructor
  · rw [paste_mul he hpe hep, hp.isIdempotentElem.eq, hx.isIdempotentElem.eq]
  · rw [paste, star_add, kron_star, kron_star, hp.isSelfAdjoint.star_eq, star_one,
      hx.isSelfAdjoint.star_eq, he.one_sub.isSelfAdjoint.star_eq]

omit [StarRing A] [StarModule ℂ A] in
theorem paste_trace (τ : A →ₗ[ℂ] ℂ) (h1 : τ 1 = 1)
    (E P : Block k A) (X : CMatrix d) :
    τ (paste E P X).trace = (d : ℂ) * τ P.trace + X.trace * (k - τ E.trace) := by
  have h : τ (1 : Block k A).trace = (k : ℂ) := by
    unfold Matrix.trace Matrix.diag
    rw [map_sum]
    simp only [Matrix.one_apply_eq, h1,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [paste, trace_add, kron_trace, kron_trace, Matrix.trace_one,
    Fintype.card_fin, map_add, map_smul, map_smul, Matrix.trace_sub, map_sub, h]
  rfl

def repack (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] (d k : ℕ) :
    Matrix (Fin d × Fin k) (Fin d × Fin k) A ≃⋆ₐ[ℂ] Block (d*k) A :=
  { Matrix.reindexAlgEquiv ℂ A finProdFinEquiv with
    map_smul' := fun _ _ => rfl
    map_star' := fun X => (Matrix.conjTranspose_reindex finProdFinEquiv finProdFinEquiv X).symm }

omit [StarModule ℂ A] in
theorem repack_trace (X : Matrix (Fin d × Fin k) (Fin d × Fin k) A) :
    (repack A d k X).trace = X.trace := by
  unfold Matrix.trace Matrix.diag
  rw [← finProdFinEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  change X (finProdFinEquiv.symm (finProdFinEquiv i))
    (finProdFinEquiv.symm (finProdFinEquiv i)) = _
  simp only [Equiv.symm_apply_apply]

/-- Under amplification, the moments split into the original and filler
terms in the proportions given by the trace of the corner. -/
theorem pasted_moment (τ : A →ₗ[ℂ] ℂ) (h1 : τ 1 = 1)
    (hd : 0 < d) (hk : 0 < k)
    {E P Q : Block k A} (he : IsStarProjection E)
    (hp : P * E = P) (hq : E * Q = Q) (X Y : CMatrix d)
    (w : ℝ) (hw : 0 < w) (ht : τ E.trace = (w : ℂ)) :
    ((∑ l, τ ((repack A d k (paste E P X) * repack A d k (paste E Q Y)) l l)) /
      ((d*k : ℕ) : ℂ)).re =
      (w / k) * ((τ (P * Q).trace).re / w) +
      (1 - w / k) * ((X * Y).trace.re / d) := by
  rw [← map_sum, ← map_mul]
  change (τ (repack A d k (paste E P X * paste E Q Y)).trace / ((d*k : ℕ) : ℂ)).re = _
  rw [repack_trace, paste_mul he hp hq,
    paste_trace τ h1, ht, Complex.div_natCast_re]
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Nat.cast_mul]
  field_simp
  <;> ring

end SynchronousBinary.Tsirelson.CentralCut
