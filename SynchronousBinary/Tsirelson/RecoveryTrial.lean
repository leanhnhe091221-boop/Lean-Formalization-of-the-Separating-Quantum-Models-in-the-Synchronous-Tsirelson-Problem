import SynchronousBinary.Tsirelson.RecoveryJets
import SynchronousBinary.Tsirelson.RecoveryTaylor
import SynchronousBinary.FourCStarTrace
import SynchronousBinary.TracialWordInput

/-! The first limit in Proposition 6.1 for families of varying algebras. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Recovery
open Filter Topology Polynomial FourGraded
open scoped ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A nonzero projection G and a resolution of the identity in a tracial
algebra. The algebra may vary with the perturbation parameter. -/
structure Trial (I : Type) [Fintype I] where
  alg : Type
  [starAlg : CStarAlgebra alg]
  [order : PartialOrder alg]
  [ordered : StarOrderedRing alg]
  τ : alg →ₚ[ℂ] ℂ
  normalized : τ 1 = 1
  cyclic : ∀ a b, τ (a*b) = τ (b*a)
  G : alg
  proj : IsStarProjection G
  pos : 0 < (τ G).re
  P : I → alg
  hp : ∀ u, IsStarProjection (P u)
  sum : ∑ i, P i = 1
  orth : ∀ i j, i ≠ j → P i * P j = 0

attribute [instance] Trial.starAlg Trial.order Trial.ordered

namespace Trial
variable {I : Type} [Fintype I] (S : Trial I)

def weight := (S.τ S.G).re
def first (u : I) := (S.τ (S.P u * S.G)).re
def second (u v : I) := (S.τ (S.P u * S.G * S.P v * S.G)).re
def moments : Moments I := fun u v => S.second u v / S.weight
def spec (a : I → ℝ) := spectralSum a S.P
def increment (a : I → ℝ) (t : ℝ) (k : ℕ) :=
  ((S.τ ((S.spec a + t • S.G)^(k+1))).re - (S.τ (S.spec a ^ (k+1))).re) / ((k:ℝ)+1)

theorem spec_mul (a : I → ℝ) (i : I) :
    S.P i * S.spec a = a i • S.P i := by
  simp only [spec,spectralSum,Finset.mul_sum,mul_smul_comm,Complex.coe_smul]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [(S.hp i).isIdempotentElem.eq]
  · intro j _ e; rw [S.orth i j e.symm,smul_zero]

theorem spec_sa (a : I → ℝ) : IsSelfAdjoint (S.spec a) := by
  change star (S.spec a) = _
  simp only [spec,spectralSum,star_sum,star_smul,RCLike.star_def,Complex.conj_ofReal,
    fun i => (S.hp i).isSelfAdjoint.star_eq]

theorem spec_norm (a : I → ℝ) : ‖S.spec a‖ ≤ ∑ u, |a u| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (S.hp i).norm_le

theorem moments_symm (i j : I) : S.moments i j = S.moments j i := by
  unfold moments second
  rw [mul_assoc (S.P i * S.G),S.cyclic,mul_assoc (S.P j * S.G)]

theorem expansion (a : I → ℝ) (t : ℝ) (ht : |t| ≤ 1) (k : ℕ) :
    |S.increment a t k - t * (∑ u, a u ^ k * S.first u) -
      t^2/2 * (∑ u, ∑ v, powDiff k (a u) (a v) * S.second u v)| ≤
      powerBound (∑ u, |a u|) k * |t|^3 := by
  let : Nontrivial S.alg := ⟨⟨1,0,fun h => by
    have h₁ := S.normalized
    rw [h,map_zero] at h₁
    exact zero_ne_one h₁⟩⟩
  have hτ : ‖realTrace S.τ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul,Real.norm_eq_abs,realTrace_apply]
    exact (Complex.abs_re_le_norm _).trans
      (TracialWords.normalized_positive_map_norm_le S.τ S.normalized x)
  exact spectral_taylor (realTrace S.τ) (fun x y => congrArg Complex.re (S.cyclic x y))
    hτ _ _ (S.spec_norm a) S.proj.norm_le a S.P S.sum (S.spec_mul a) k t ht

end Trial

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem divided_pow (a : I → ℝ) (hi : Function.Injective a) (k : ℕ) (u v : I) :
    divided a (X^k) u v = powDiff k (a u) (a v) := by
  by_cases e : u = v
  · subst v
    simp [divided,derivative_X_pow,powDiff_self]
  · simp [divided,e,powDiff_of_ne k _ _ (hi.ne e)]

namespace Trial

/-- The two first-order terms have the same nuisance vector up to sign. -/
def variation (S T : Trial I) (t : ℝ) (u : I) :=
  2 / t * (T.first u - S.first u) / S.weight

private theorem divide_cubic (x b t w : ℝ) (ht : t ≠ 0) (hw : 0 < w)
    (h : |t^2/2 * w * x| ≤ b * |t|^3) : |x| ≤ 2*b/w * |t| := by
  have hp : 0 < t^2/2 * w := mul_pos (half_pos (sq_pos_of_ne_zero ht)) hw
  rw [abs_mul, abs_of_pos hp] at h
  apply le_of_mul_le_mul_left _ hp
  refine h.trans_eq ?_
  have he : |t|^3 = t^2 * |t| := by rw [pow_succ, sq_abs]
  rw [he]
  field_simp <;> ring

theorem compare (S T : Trial I) (hw : T.weight = S.weight)
    (a : I → ℝ) (hi : Function.Injective a) (t : ℝ) (ht : t ≠ 0) (hle : |t| ≤ 1)
    (k : ℕ) (h : T.increment a t k = S.increment a t k) :
    |jetTest a (X^k) (S.variation T t) (T.moments - S.moments)| ≤
      4 * powerBound (∑ u, |a u|) k / S.weight * |t| := by
  let r (U : Trial I) := U.increment a t k - t * (∑ u, a u ^ k * U.first u) -
    t^2/2 * (∑ u, ∑ v, powDiff k (a u) (a v) * U.second u v)
  have he :
      t^2/2 * S.weight * jetTest a (X^k) (S.variation T t) (T.moments - S.moments) =
      r S - r T := by
    have hw' : S.weight ≠ 0 := S.pos.ne'
    simp only [jetTest,variation,Pi.sub_apply,moments,hw,eval_pow,eval_X,divided_pow a hi,r,h]
    rw [mul_add]
    have h1 : (t^2/2 * S.weight) * (∑ u, a u^k * (2/t * (T.first u - S.first u) / S.weight)) =
        t * (∑ u, a u^k * T.first u) - t * (∑ u, a u^k * S.first u) := by
      simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      field_simp <;> ring
    have h2 : (t^2/2 * S.weight) * (∑ u, ∑ v, powDiff k (a u) (a v) *
        (T.second u v / S.weight - S.second u v / S.weight)) =
        t^2/2 * (∑ u, ∑ v, powDiff k (a u) (a v) * T.second u v) -
        t^2/2 * (∑ u, ∑ v, powDiff k (a u) (a v) * S.second u v) := by
      simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      field_simp <;> ring
    rw [h1,h2]
    ring
  let b := powerBound (∑ u, |a u|) k
  have hc : |r S - r T| ≤ (2*b) * |t|^3 := by
    refine (abs_sub _ _).trans ?_
    rw [two_mul,add_mul]
    exact add_le_add (S.expansion a t hle k) (T.expansion a t hle k)
  rw [← he] at hc
  have hb := divide_cubic _ _ t S.weight ht S.pos hc
  rwa [show (2:ℝ) * (2*b) = 4*b by ring] at hb

end Trial
end SynchronousBinary.Tsirelson.Recovery
