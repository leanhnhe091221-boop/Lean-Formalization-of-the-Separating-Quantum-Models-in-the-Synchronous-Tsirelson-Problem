import SynchronousBinary.Tsirelson.BinaryModels
import SynchronousBinary.ProjectionRelationTransfer
import SynchronousBinary.VonNeumannCStarOrder

/-! Quantitative preservation of a real affine relation by an approximate Gram
matrix. Adjoin the identity as the extra index `none`. This also applies to an
exact synchronous spatial realization, with zero error. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
namespace SynchronousBinary.Tsirelson.Binary
open GrowthAnalysis QuantumCorrelations CommutingStrategy
open scoped TensorProduct ComplexOrder InnerProductSpace
variable {ι : Type}
open Finset ProjectionRelationTransfer
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def dot (x y : H) : ℝ := (inner ℂ x y).re

lemma dot_symm (x y : H) : dot x y = dot y x := inner_re_symm (𝕜 := ℂ) _ _
lemma dot_self (x : H) : dot x x = ‖x‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
lemma dot_bound (x y : H) : |dot x y| ≤ ‖x‖*‖y‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
lemma dot_sub_left (x y z : H) : dot (x-y) z = dot x z - dot y z := by
  simp [dot,inner_sub_left]

lemma dot_change {x y z : H} {d ε t : ℝ} (hx : ‖x-y‖ ≤ d) (hz : ‖z‖ ≤ 1)
    (h : |dot y z - t| ≤ ε) : |dot x z - t| ≤ ε + d := by
  have hh := dot_bound (x-y) z
  rw [dot_sub_left] at hh
  exact (abs_sub_le _ (dot y z) _).trans (by
    rw [add_comm ε]
    exact add_le_add (hh.trans ((mul_le_of_le_one_right (norm_nonneg _) hz).trans hx)) h)

variable [Fintype ι]

lemma gram_sum (z : ι → H) (c : ι → ℝ) :
    ‖∑ i, c i • z i‖^2 = ∑ i, ∑ j, c i * c j * dot (z i) (z j) := by
  rw [← dot_self]
  have h (x y : H) (a b : ℝ) : dot (a • x) (b • y) = a*b*dot x y := by
    rw [dot,← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul,dot,mul_assoc]
  simp only [dot,sum_inner,inner_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => h _ _ _ _

lemma gram_estimate (z : ι → H) (c : ι → ℝ) (m : Moments ι) {δ : ℝ} (hd : 0 ≤ δ)
    (he : ∀ i j, |dot (z i) (z j) - m i j| ≤ δ)
    (hzero : (∑ i, ∑ j, c i * c j * m i j) = 0) :
    ‖∑ i, c i • z i‖ ≤ (∑ i, |c i|) * Real.sqrt δ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [gram_sum,mul_pow,Real.sq_sqrt hd,pow_two,← sub_zero (∑ i, ∑ j,
    c i*c j*dot (z i) (z j)),← hzero,Finset.sum_mul_sum,Finset.sum_mul,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sub,← abs_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (he i j) (abs_nonneg _)

theorem affine_residual {m : Moments ι} (r : NormalTracialRealization m) (c₀ : ℝ)
    (c : ι → ℝ) (hrel : c₀ • (1 : r.algebra.toStarSubalgebra) + ∑ i, c i • r.projections i = 0)
    (x : H) (hx : ‖x‖ = 1) (z : ι → H) {δ : ℝ} (hd : 0 ≤ δ)
    (hm : ∀ i, |dot x (z i) - m i i| ≤ δ)
    (he : ∀ i j, |dot (z i) (z j) - m i j| ≤ δ) :
    ‖c₀ • x + ∑ i, c i • z i‖ ≤ (|c₀| + ∑ i, |c i|) * Real.sqrt δ := by
  let P (i : Option ι) := i.elim (1 : r.algebra.toStarSubalgebra) r.projections
  let b (i : Option ι) := i.elim c₀ c
  let Z (i : Option ι) := i.elim x z
  let M (i j) := (r.trace (P i * P j)).re
  have hs (i : Option ι) : IsSelfAdjoint (P i) := by
    cases i with
    | none => exact IsSelfAdjoint.one _
    | some i => exact (r.isProjection i).isSelfAdjoint
  have hz : ∑ i, b i • P i = 0 := by
    simpa only [b,P,Fintype.sum_option,Option.elim_none,Option.elim_some] using hrel
  have h₀ : (∑ i, ∑ j, b i*b j*M i j) = 0 := by
    unfold M
    rw [← real_gram_sum _ _ hs,hz,star_zero,zero_mul,map_zero,Complex.zero_re]
  have hdiag (i) : (r.trace (r.projections i)).re = m i i := by
    rw [r.moments,(r.isProjection i).isIdempotentElem.eq]
  have h (i j : Option ι) : |dot (Z i) (Z j) - M i j| ≤ δ := by
    cases i with
    | none =>
      cases j with
      | none => simpa [Z,P,M,dot_self,hx,r.normalized] using hd
      | some j => simpa [Z,P,M,hdiag] using hm j
    | some i =>
      cases j with
      | none => rw [dot_symm]; simpa [Z,P,M,hdiag] using hm i
      | some j => simpa only [Z,P,M,Option.elim_some,r.moments] using he i j
  simpa only [b,Z,Fintype.sum_option,Option.elim_none,Option.elim_some] using
    gram_estimate Z b M hd h h₀

end SynchronousBinary.Tsirelson.Binary
