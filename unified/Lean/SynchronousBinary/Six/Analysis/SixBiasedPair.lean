import SynchronousBinary.Six.Analysis.SixContinuousLaws
import SynchronousBinary.Shared.Projections.ProjectionDifferenceTrace
import SynchronousBinary.Six.Analysis.SixPOVMColumn

/-! The biased pairs in the first five measurements (`front.tex`). A pair `p,q`
encodes `H = (p-q) + δ(p+q-1)` rather than the ordinary difference used by the
eight-question clock. Its signed spectral imbalance has only two possible atoms.
This is proved by tracial cancellation, without assuming a simultaneous diagonalization. -/
noncomputable section
namespace SynchronousBinary.Six
open scoped ComplexOrder CStarAlgebra
variable {A : Type*} [CStarAlgebra A]

def biased (p q : A) (δ : ℝ) := (p-q) + δ • (p+q-1)

private theorem anti_trace_cancel (τ : A →ₗ[ℝ] ℝ) (hτ : ∀ a b, τ (a*b) = τ (b*a))
    {x y z : A} (hxy : y*x = -(x*y)) (hyz : Commute y z) : τ (x*(y*y)*z) = 0 := by
  have h : τ (x*(y*y)*z) = -τ (x*(y*y)*z) := calc
    _ = τ ((x*y*z)*y) := by simp only [mul_assoc]; rw [hyz.eq]
    _ = τ (y*(x*y*z)) := hτ _ _
    _ = _ := by rw [← mul_assoc, ← mul_assoc, hxy, neg_mul, neg_mul, map_neg]; simp only [mul_assoc]
  linarith

/-- If `T = l·1 + k·y²` and `x` anticommutes with `y`, the signed trace
`τ(x ·)` on `T` is concentrated at `l`. No faithfulness is needed. -/
private theorem signed_trace_atom (τ : A →ₗ[ℝ] ℝ) (hτ : ∀ a b, τ (a*b) = τ (b*a))
    (ct : Continuous τ) (x y T : A) (l k : ℝ) (hT : IsSelfAdjoint T)
    (hyx : y*x = -(x*y)) (eqT : T = l • 1 + k • (y*y)) (f : ℝ → ℝ) (hf : Continuous f) :
    τ (x * cfc f T) = f l * τ x := by
  have commute : Commute y T := by
    rw [eqT]
    exact ((Commute.one_right y).smul_right l).add_right (((Commute.refl y).mul_right (.refl _)).smul_right k)
  have mom (n : ℕ) : τ (x*T^n) = l^n * τ x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hz := anti_trace_cancel τ hτ hyx (commute.pow_right n)
      rw [pow_succ' T, ← mul_assoc x T, show x*T = l • x + k • (x*(y*y)) by rw [eqT]; simp [mul_add]]
      simp only [add_mul, smul_mul_assoc, map_add, map_smul,
        smul_eq_mul, hz, ih, mul_zero, add_zero, pow_succ']
      ring
  let μ := τ.comp (LinearMap.mulLeft ℝ x)
  let s := algebraMap ℝ A l
  have hm : SameMoments μ μ T s := by
    intro n
    change τ (x*T^n) = τ (x*(algebraMap ℝ A l)^n)
    rw [← map_pow, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul, smul_eq_mul, mom]
  have hc : Continuous μ := ct.comp (continuous_const.mul continuous_id)
  have H := hm.continuous_tests hc hc hT (cfc_predicate_algebraMap (p := IsSelfAdjoint) l) f hf
  change τ (x*cfc f T) = τ (x*cfc f (algebraMap ℝ A l)) at H
  rw [cfc_algebraMap (A := A) l f] at H
  simpa only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul,
    smul_eq_mul] using H

/-- The real trace of `H f(H²)` is fixed by the two marginals alone. -/
theorem biased_signed_trace (τ : A →ₗ[ℝ] ℝ) (hτ : ∀ a b, τ (a*b) = τ (b*a)) (ct : Continuous τ)
    (p q : A) (hp : IsStarProjection p) (hq : IsStarProjection q) (δ : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    let H := biased p q δ
    τ (H*cfc f (H*H)) = f 1 * τ (p-q) + δ * (f (δ^2) * τ (p+q-1)) := by
  let D := p-q
  let K := p+q-1
  let H := biased p q δ
  have anti : K*D = -(D*K) := by
    simpa only [neg_mul] using difference_anticommute p q hp.isIdempotentElem.eq hq.isIdempotentElem.eq
  have anti' : D*K = -(K*D) := by rw [anti, neg_neg]
  have kk : K*K = 1-D*D := difference_square p q hp.isIdempotentElem.eq hq.isIdempotentElem.eq
  have sa : IsSelfAdjoint H := (hp.isSelfAdjoint.sub hq.isSelfAdjoint).add
    ((IsSelfAdjoint.all δ).smul ((hp.isSelfAdjoint.add hq.isSelfAdjoint).sub (IsSelfAdjoint.one _)))
  have hH : H*H = D*D + δ^2 • (K*K) := by
    change (D + δ • K)*(D + δ • K) = _
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, anti, smul_neg, sq]
    module
  have hDform : H*H = (1:ℝ) • 1 + (δ^2-1) • (K*K) := by rw [hH, kk]; module
  have hKform : H*H = δ^2 • 1 + (1-δ^2) • (D*D) := by rw [hH, kk]; module
  have sa2 : IsSelfAdjoint (H*H) := by simpa only [sq] using sa.pow 2
  have hd := signed_trace_atom τ hτ ct D K (H*H) 1 (δ^2-1) sa2 anti hDform f hf
  have hk := signed_trace_atom τ hτ ct K D (H*H) (δ^2) (1-δ^2) sa2 anti' hKform f hf
  change τ ((D + δ • K) * cfc f (H*H)) = _
  rw [add_mul, smul_mul_assoc, map_add, map_smul, hd, hk, smul_eq_mul]

/-- In particular the square of the negative part is fixed by the trace of `H²`
and the mass difference. This is the energy used to recover the common negative
support in the arbitrary realization of the table. -/
theorem biased_negative_square [PartialOrder A] [StarOrderedRing A] {τ : A →ₗ[ℝ] ℝ} (hτ : ∀ a b, τ (a*b) = τ (b*a)) (ct : Continuous τ)
    (p q : A) (hp : IsStarProjection p) (hq : IsStarProjection q) (δ : ℝ)
    (hs : τ (p+q-1) = 0) : let H := biased p q δ
    τ (H⁻*H⁻) = (τ (H*H) - τ (p-q))/2 := by
  let H := biased p q δ
  have sa : IsSelfAdjoint H := (hp.isSelfAdjoint.sub hq.isSelfAdjoint).add
    ((IsSelfAdjoint.all δ).smul ((hp.isSelfAdjoint.add hq.isSelfAdjoint).sub (IsSelfAdjoint.one _)))
  have ht := biased_signed_trace τ hτ ct p q hp hq δ Real.sqrt Real.continuous_sqrt
  change τ (H*cfc Real.sqrt (H*H)) = _ at ht
  have hAbs : CFC.abs H = cfc Real.sqrt (H*H) := by
    rw [CFC.abs, sa.star_eq, CFC.sqrt_eq_real_sqrt (H*H) sa.mul_self_nonneg, cfcₙ_eq_cfc]
  rw [← hAbs, hs, mul_zero, mul_zero, add_zero, Real.sqrt_one, one_mul] at ht
  have habs : H*CFC.abs H = H⁺*H⁺-H⁻*H⁻ := by
    nth_rw 1 [← CFC.posPart_sub_negPart H sa]
    rw [← CFC.posPart_add_negPart H sa]
    noncomm_ring [CFC.posPart_mul_negPart H, CFC.negPart_mul_posPart H]
  have hsq : H*H = H⁺*H⁺+H⁻*H⁻ := by
    nth_rw 1 2 [← CFC.posPart_sub_negPart H sa]
    noncomm_ring [CFC.posPart_mul_negPart H, CFC.negPart_mul_posPart H]
  rw [habs, map_sub] at ht
  change τ (H⁻*H⁻) = (τ (H*H) - τ (p-q))/2
  rw [hsq, map_add]
  linarith

end SynchronousBinary.Six
