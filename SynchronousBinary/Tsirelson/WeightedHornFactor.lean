import SynchronousBinary.Tsirelson.WeightedHornStates

/-! An extreme tracial state generates a factor. A centered central
self-adjoint contraction gives two tracial states by the densities
1 + z and 1 - z. Extremality makes the two states equal, and the GNS
vacuum is cyclic for the image of the input algebra. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open TracialGNS VonNeumannFactor
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (ht : ∀ x y, τ (x*y) = τ (y*x))
local notation "B" => VonNeumannAlgebra.toStarSubalgebra (vonNeumannAlgebra τ ht)
local notation "ν" => vonNeumannTrace τ ht
local notation "π" => intoVonNeumann τ ht

theorem gns_orthogonal_zero (P : B) (hp : IsSelfAdjoint P)
    (h : ∀ a : A, ν (P * π a) = 0) : P = 0 := by
  have hz (v : τ.GNS) : inner ℂ (vacuum τ) ((P : τ.GNS →L[ℂ] τ.GNS) v) = 0 := by
    induction v using UniformSpace.Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih p =>
      have he := h (τ.ofPreGNS p)
      change inner ℂ (vacuum τ) ((P : τ.GNS →L[ℂ] τ.GNS)
        (τ.gnsStarAlgHom (τ.ofPreGNS p) (vacuum τ))) = 0 at he
      rwa [left_vacuum, PositiveLinearMap.toPreGNS_ofPreGNS] at he
  apply vonNeumannTrace_faithful τ ht
  rw [hp.star_eq]
  exact hz ((P : τ.GNS →L[ℂ] τ.GNS) (vacuum τ))

theorem central_state (P : B) (hp : 0 ≤ P) (hc : ∀ a : B, Commute P a) (hP : ν P = 1) :
    (fun a : A => ν (P * π a)) ∈ traces A := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals dsimp only
  · rw [map_one, mul_one, hP]
  · intro x y
    rw [map_add,mul_add,map_add]
  · intro c x
    rw [map_smul,mul_smul_comm,map_smul,smul_eq_mul]
  · intro x y
    rw [map_mul π,map_mul π,← mul_assoc,vonNeumannTrace_cyclic τ ht _ (π y),
      ← mul_assoc,← (hc (π y)).eq,mul_assoc]
  · intro x hx
    exact (ν).map_nonneg ((hc (π x)).mul_nonneg hp (map_nonneg π hx))

theorem extreme_contraction_zero (hτ : τ 1 = 1)
    (he : (fun x => τ x) ∈ (traces A).extremePoints ℝ)
    (P : B) (hp : IsSelfAdjoint P) (hc : ∀ a : B, Commute P a)
    (hP : ν P = 0) (hn : ‖P‖ = 1) : P = 0 := by
  have hlow : 0 ≤ 1 + P := by
    have h := hp.neg.le_algebraMap_norm_self
    rw [norm_neg, hn, map_one] at h
    exact neg_le_iff_add_nonneg.mp h
  have hhigh : 0 ≤ 1 - P := by
    have h := hp.le_algebraMap_norm_self
    rw [hn,map_one] at h
    exact sub_nonneg.mpr h
  have hp' := central_state τ ht _ hlow
    (fun a => (Commute.one_left a).add_left (hc a))
    (by rw [map_add,vonNeumannTrace_one,hτ,hP,add_zero])
  have hn' := central_state τ ht _ hhigh
    (fun a => (Commute.one_left a).sub_left (hc a))
    (by rw [map_sub,vonNeumannTrace_one,hτ,hP,sub_zero])
  have hmid : (fun a => τ a) ∈ openSegment ℝ (fun a : A => ν ((1+P)*π a))
      (fun a : A => ν ((1-P)*π a)) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext a
    simp only [Pi.add_apply,Pi.smul_apply,add_mul,sub_mul,one_mul,map_add,map_sub,
      vonNeumannTrace_into,← Complex.coe_smul,smul_eq_mul,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  have heq := he.2 hp' hn' hmid
  apply gns_orthogonal_zero τ ht P hp
  intro a
  have h := congrFun heq a
  simp only [add_mul,one_mul,map_add,vonNeumannTrace_into] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem extreme_center_sa (hτ : τ 1 = 1)
    (he : (fun x => τ x) ∈ (traces A).extremePoints ℝ)
    (Z : B) (hz : IsSelfAdjoint Z) (hc : ∀ a : B, Commute Z a) :
    Z = (ν Z) • (1:B) := by
  let T := Z - (ν Z) • (1:B)
  have ht' : IsSelfAdjoint T := by
    change star (Z - (ν Z) • (1:B)) = _
    rw [star_sub,star_smul, ← map_star,hz.star_eq,star_one]
  have hct (a : B) : Commute T a := (hc a).sub_left ((Commute.one_left a).smul_left _)
  have hT : ν T = 0 := by
    unfold T
    rw [map_sub,map_smul,vonNeumannTrace_one,hτ,smul_eq_mul,mul_one,sub_self]
  apply sub_eq_zero.mp
  change T = 0
  by_contra hn
  have hN := norm_ne_zero_iff.mpr hn
  let P := ‖T‖⁻¹ • T
  have hsa : IsSelfAdjoint P := (IsSelfAdjoint.all _).smul ht'
  have hP : ν P = 0 := by
    unfold P
    rw [← Complex.coe_smul,map_smul,hT,smul_zero]
  have hp : ‖P‖ = 1 := by
    unfold P
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hN]
  have hp0 := extreme_contraction_zero τ ht hτ he P hsa (fun a => (hct a).smul_left _) hP hp
  rw [hp0,norm_zero] at hp
  exact zero_ne_one hp

/-- Extreme traces have factorial GNS extensions. -/
theorem extreme_factor (hτ : τ 1 = 1)
    (he : (fun x => τ x) ∈ (traces A).extremePoints ℝ) :
    IsFactor (vonNeumannAlgebra τ ht) := by
  intro Z hc
  have hc' (a : B) : Commute (star Z) a := by
    have h := congrArg star (hc (star a)).eq
    rw [star_mul,star_mul,star_star] at h
    exact h.symm
  let X := Z + star Z
  let Y := Complex.I • Z + star (Complex.I • Z)
  have hx : IsSelfAdjoint X := by simp [IsSelfAdjoint,X,add_comm]
  have hy : IsSelfAdjoint Y := by simp [IsSelfAdjoint,Y,add_comm]
  have hX := extreme_center_sa τ ht hτ he X hx (fun a => (hc a).add_left (hc' a))
  have hY := extreme_center_sa τ ht hτ he Y hy (fun a => by
    unfold Y
    rw [star_smul]
    exact ((hc a).smul_left _).add_left ((hc' a).smul_left _))
  refine ⟨(2:ℂ)⁻¹ * (ν X - Complex.I * ν Y), ?_⟩
  rw [mul_smul,sub_smul,mul_smul,← hX,← hY]
  unfold X Y
  rw [star_smul, Complex.star_def, Complex.conj_I, smul_add Complex.I, smul_smul, smul_smul,
    mul_neg, Complex.I_mul_I, neg_neg, neg_smul, one_smul, one_smul]
  module

end SynchronousBinary.Tsirelson.Weighted.Horn
