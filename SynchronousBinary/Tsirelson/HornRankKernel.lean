import SynchronousBinary.Tsirelson.HornRankDef

/-! Rank-nullity in a rectangular matrix over the traced algebra.
For a projection P sent into Q by T, the excess trace of P over
that of Q can be placed in a right kernel projection of T. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open Matrix
open scoped ComplexOrder

namespace FlagRank
variable {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {I R : Type} [Fintype I] [Fintype R]

def mass (τ : B →ₚ[ℂ] ℂ) (P : Matrix I I B) : ℝ := ∑ i, (τ (P i i)).re

omit [StarOrderedRing B] in
lemma cyclic (τ : B →ₚ[ℂ] ℂ) (ht : ∀ x y, τ (x*y) = τ (y*x))
    (P Q : Matrix I I B) : mass τ (P*Q) = mass τ (Q*P) := by
  simp only [mass,mul_apply,map_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg Complex.re (ht _ _)

omit [StarOrderedRing B] in
lemma mass_sub (τ : B →ₚ[ℂ] ℂ) (P Q : Matrix I I B) :
    mass τ (P-Q) = mass τ P - mass τ Q := by
  simp only [mass,Matrix.sub_apply,map_sub,Complex.sub_re,Finset.sum_sub_distrib]

lemma mass_pos (τ : B →ₚ[ℂ] ℂ) {P : Matrix I I B} (hp : IsStarProjection P) :
    0 ≤ mass τ P := by
  have he : star P * P = P := by rw [hp.isSelfAdjoint.star_eq,hp.isIdempotentElem.eq]
  rw [←he]
  apply Finset.sum_nonneg
  intro i _
  simp only [mul_apply,star_eq_conjTranspose,conjTranspose_apply]
  exact (map_nonneg τ (Finset.sum_nonneg (fun j _ => star_mul_self_nonneg _))).1

omit [PartialOrder B] [StarOrderedRing B] in
lemma diff_proj {P Q : Matrix I I B} (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (h : P*Q = Q) : IsStarProjection (P-Q) := by
  have hh := congrArg star h
  rw [star_mul,hp.isSelfAdjoint.star_eq,hq.isSelfAdjoint.star_eq] at hh
  refine ⟨?_,hp.isSelfAdjoint.sub hq.isSelfAdjoint⟩
  change (P-Q)*(P-Q) = _
  rw [sub_mul,mul_sub,mul_sub,hp.isIdempotentElem.eq,hq.isIdempotentElem.eq,h,hh,
    sub_self,sub_zero]

lemma square_kernel [DecidableEq I] (hpolar : MatrixPolar B)
    (τ : B →ₚ[ℂ] ℂ) (ht : ∀ x y, τ (x*y) = τ (y*x))
    {X P Q : Matrix I I B} (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (hx : X*P = X) (hy : Q*X = X) :
    ∃ K : Matrix I I B, IsStarProjection K ∧ K*P=K ∧ X*K=0 ∧
      mass τ P ≤ mass τ Q + mass τ K := by
  obtain ⟨V,hi,hf,he,ha,hb⟩ := hpolar I X P Q hp hq hx hy
  refine ⟨P-star V*V,diff_proj hp hi ha,?_,?_,?_⟩
  · have hh := congrArg star ha
    rw [star_mul,hp.isSelfAdjoint.star_eq,hi.isSelfAdjoint.star_eq] at hh
    rw [sub_mul,hp.isIdempotentElem.eq,hh]
  · rw [mul_sub,hx,he,sub_self]
  · have hh := mass_pos τ (diff_proj hq hf hb)
    rw [mass_sub] at hh
    rw [mass_sub,cyclic τ ht (star V)]
    linarith

omit [PartialOrder B] [StarOrderedRing B] in
lemma block_proj {P : Matrix I I B} {Q : Matrix R R B} (hp : IsStarProjection P)
    (hq : IsStarProjection Q) : IsStarProjection (fromBlocks P 0 0 Q) := by
  constructor
  · change fromBlocks P 0 0 Q * fromBlocks P 0 0 Q = _
    simp only [fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,
      hp.isIdempotentElem.eq,hq.isIdempotentElem.eq]
  · change star (fromBlocks P 0 0 Q) = _
    simp only [star_eq_conjTranspose,fromBlocks_conjTranspose,conjTranspose_zero]
    rw [←star_eq_conjTranspose,←star_eq_conjTranspose,hp.isSelfAdjoint.star_eq,hq.isSelfAdjoint.star_eq]

omit [StarOrderedRing B] in
lemma block_mass (τ : B →ₚ[ℂ] ℂ) (P : Matrix I I B) (Q : Matrix R R B) :
    mass τ (fromBlocks P 0 0 Q) = mass τ P + mass τ Q := by
  simp only [mass,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₂₂]

omit [StarOrderedRing B] in
lemma mass_zero (τ : B →ₚ[ℂ] ℂ) : mass τ (0 : Matrix I I B) = 0 := by simp [mass]

omit [PartialOrder B] [StarOrderedRing B] in
lemma block_lt {P : Matrix I I B} {K : Matrix (I ⊕ R) (I ⊕ R) B}
    (hp : IsStarProjection P) (hk : IsStarProjection K) (h : K*fromBlocks P 0 0 0 = K) :
    ∃ L : Matrix I I B, K = fromBlocks L 0 0 0 := by
  have h' := congrArg star h
  rw [star_mul,hk.isSelfAdjoint.star_eq,
    (block_proj hp (IsStarProjection.zero (Matrix R R B))).isSelfAdjoint.star_eq] at h'
  have hs : fromBlocks P 0 0 0 * K * fromBlocks P 0 0 0 = K := by rw [h',h]
  conv_lhs at hs => rw [← fromBlocks_toBlocks K]
  simp only [fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero] at hs
  exact ⟨_,hs.symm⟩

theorem rectangular [DecidableEq I] [DecidableEq R] (hpolar : MatrixPolar B)
    (τ : B →ₚ[ℂ] ℂ) (ht : ∀ x y, τ (x*y) = τ (y*x))
    (T : Matrix R I B) {P : Matrix I I B} {Q : Matrix R R B}
    (hp : IsStarProjection P) (hq : IsStarProjection Q) (hy : Q * (T*P) = T*P) :
    ∃ K : Matrix I I B, IsStarProjection K ∧ K*P=K ∧ T*K=0 ∧
      mass τ P ≤ mass τ Q + mass τ K := by
  let X := fromBlocks (0 : Matrix I I B) 0 (T*P) (0 : Matrix R R B)
  have hx : X * fromBlocks P 0 0 0 = X := by
    simp only [X,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,Matrix.mul_assoc,
      hp.isIdempotentElem.eq]
  have hx' : fromBlocks 0 0 0 Q * X = X := by
    simp only [X,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,hy]
  obtain ⟨L,hl,h₁,h₂,h₃⟩ := square_kernel hpolar τ ht
    (block_proj hp (IsStarProjection.zero (Matrix R R B))) (block_proj (IsStarProjection.zero (Matrix I I B)) hq) hx hx'
  obtain ⟨K,rfl⟩ := block_lt hp hl h₁
  have hk := congrArg Matrix.toBlocks₁₁ h₁
  simp only [fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,toBlocks_fromBlocks₁₁] at hk
  have hk' := congrArg star hk
  have ha := congrArg Matrix.toBlocks₁₁ hl.isSelfAdjoint.star_eq
  simp only [star_eq_conjTranspose,fromBlocks_conjTranspose,toBlocks_fromBlocks₁₁] at ha
  change star K=K at ha
  rw [star_mul,ha,hp.isSelfAdjoint.star_eq] at hk'
  refine ⟨K,⟨?_,ha⟩,hk,?_,?_⟩
  · have h := congrArg Matrix.toBlocks₁₁ hl.isIdempotentElem.eq
    change K*K=K
    simpa only [fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,toBlocks_fromBlocks₁₁] using h
  · have h := congrArg Matrix.toBlocks₂₁ h₂
    simp only [X,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,
      toBlocks_fromBlocks₂₁,Matrix.mul_assoc,hk'] at h
    exact h
  · simpa only [block_mass,mass_zero,add_zero,zero_add] using h₃

end FlagRank

end SynchronousBinary.Tsirelson.Weighted.Horn
