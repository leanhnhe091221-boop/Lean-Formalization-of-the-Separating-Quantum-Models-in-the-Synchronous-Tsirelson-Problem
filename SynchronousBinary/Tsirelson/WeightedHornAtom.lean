import SynchronousBinary.Tsirelson.WeightedHornTransfer
import SynchronousBinary.FactorCorners
import SynchronousBinary.MatrixFrame

/-! The atomic case of the finite-factor reduction. A minimal nonzero
projection has a scalar corner. Its trace is positive by faithfulness. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open VonNeumannOrder OperatorSupport TracialPositivePart VonNeumannFactor
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (N : VonNeumannAlgebra H)
local notation "A" => N.toStarSubalgebra
variable (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ)

def Atom (P : A) : Prop :=
  IsStarProjection P ∧ P ≠ 0 ∧ ∀ Q : A, IsStarProjection Q → Q ≤ P → Q ≠ 0 → Q = P

theorem atom_trace_pos (hf : ∀ x, τ (star x*x) = 0 → x = 0) {P : A} (hp : Atom N P) :
    0 < (τ P).re := by
  have h := τ.map_nonneg hp.1.nonneg
  refine lt_of_le_of_ne h.1 fun he => hp.2.1 (hf P ?_)
  rw [hp.1.isSelfAdjoint.star_eq,hp.1.isIdempotentElem.eq]
  exact Complex.ext he.symm h.2.symm

theorem atom_centered_zero (hf : ∀ x, τ (star x*x) = 0 → x = 0)
    {P : A} (hp : Atom N P) {Z : A} (hz : IsSelfAdjoint Z)
    (hs : P*Z = Z) (hτ : τ Z = 0) : Z = 0 := by
  let Q := support N Z⁺
  have hq : IsStarProjection Q := support_isProjection N _
  have he : Q * Z = Z⁺ := positive_support_mul N Z hz
  have he' : Z * Q = Z⁺ := by
    simpa only [star_mul,hz.star_eq,hq.isSelfAdjoint.star_eq,
      (CFC.posPart_nonneg Z).isSelfAdjoint.star_eq] using congrArg star he
  have hplus : P * Z⁺ = Z⁺ := by rw [← he',← mul_assoc,hs]
  have hle : Q ≤ P := leftSupport_minimal ((Z⁺ : A) : H →L[ℂ] H) (P : H →L[ℂ] H) (hp.1.map N.toStarSubalgebra.subtype)
    (congrArg Subtype.val hplus)
  have aux (a : A) (ha : 0 ≤ a) (ht : τ a = 0) : a = 0 := by
    have hc : CFC.sqrt a = 0 := hf _ (by
      rw [(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self a ha,ht])
    rw [← CFC.sqrt_mul_sqrt_self a ha,hc,zero_mul]
  by_cases h : Q = 0
  · rw [h,zero_mul] at he
    have hneg := CFC.posPart_sub_negPart Z hz
    rw [← he,zero_sub] at hneg
    have ht : τ Z⁻ = 0 := by rwa [← hneg,map_neg,neg_eq_zero] at hτ
    rw [← hneg,aux _ (CFC.negPart_nonneg Z) ht,neg_zero]
  · rw [hp.2.2 _ hq hle h,hs] at he
    exact aux Z (he.symm ▸ CFC.posPart_nonneg Z) hτ

theorem atom_corner_scalar (hf : ∀ x, τ (star x*x) = 0 → x = 0)
    {P : A} (hp : Atom N P) {Z : A} (hl : P*Z = Z) (hr : Z*P = Z) :
    Z = (τ Z / τ P) • P := by
  have hpn : τ P ≠ 0 := by
    intro h
    have h' := atom_trace_pos N τ hf hp
    rw [h,Complex.zero_re] at h'
    exact lt_irrefl _ h'
  let T := Z - (τ Z / τ P) • P
  have ht : τ T = 0 := by
    unfold T
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hpn,sub_self]
  have hlt : P*T = T := by
    unfold T
    rw [mul_sub,hl,mul_smul_comm,hp.1.isIdempotentElem.eq]
  have hrt : T*P = T := by
    unfold T
    rw [sub_mul,hr,smul_mul_assoc,hp.1.isIdempotentElem.eq]
  have aux (U : A) (hu : τ U = 0) (hu₁ : P*U = U) (hu₂ : U*P = U) :
      U + star U = 0 := by
    have hs : P * star U = star U := by
      simpa only [star_mul,hp.1.isSelfAdjoint.star_eq] using congrArg star hu₂
    apply atom_centered_zero N τ hf hp
    · simp [IsSelfAdjoint,add_comm]
    · rw [mul_add,hu₁,hs]
    · rw [map_add,map_star,hu,star_zero,add_zero]
  have h₁ := aux T ht hlt hrt
  have h₂ := aux (Complex.I • T) (by rw [map_smul,ht,smul_zero])
    (by rw [mul_smul_comm,hlt]) (by rw [smul_mul_assoc,hrt])
  rw [star_smul, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
    ← smul_add] at h₂
  have h₃ := (smul_eq_zero.mp h₂).resolve_left Complex.I_ne_zero
  apply sub_eq_zero.mp
  change T = 0
  have he : (2:ℂ) • T = 0 := by
    rw [two_smul]
    calc
      T + T = (T + star T) + (T + -star T) := by abel
      _ = 0 := by rw [h₁,h₃,zero_add]
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

end SynchronousBinary.Tsirelson.Weighted.Horn
