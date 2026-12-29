import SynchronousBinary.Tsirelson.RigidTraceStability
import SynchronousBinary.Tsirelson.RigidTraceComparison
import SynchronousBinary.VonNeumannPolarIntertwining

/-! Polar rounding estimates. For a self-adjoint operator, take the sign
which is positive on the kernel, using the support of its negative part. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid.LinearRepair
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder VonNeumannFactor

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

lemma polar_bound (τ : B →ₚ[ℂ] ℂ) {X U A : B} (ha : 0 ≤ A)
    (hu : star U*U = 1) (hx : U*A = X) :
    ‖τ.toPreGNS (X-U)‖ ≤ ‖τ.toPreGNS (star X*X-1)‖ := by
  have he : star X*X=A*A := by
    rw [←hx,star_mul,ha.isSelfAdjoint.star_eq,mul_assoc,←mul_assoc (star U),hu,one_mul]
  have hf : star (X-U)*(X-U)=(A-1)*(A-1) := by
    rw [show X-U=U*(A-1) by rw [mul_sub,hx,mul_one],star_mul,star_sub,
      star_one,ha.isSelfAdjoint.star_eq,mul_assoc,←mul_assoc (star U),hu,one_mul]
  have hp : 0 ≤ A*A+A+A := add_nonneg (add_nonneg (by
    simpa only [ha.isSelfAdjoint.star_eq] using star_mul_self_nonneg A) ha) ha
  have hle : star (X-U)*(X-U) ≤ star (star X*X-1)*(star X*X-1) := by
    rw [he,hf,star_sub,star_mul,star_one,ha.isSelfAdjoint.star_eq,← sub_nonneg]
    rw [show (A*A-1)*(A*A-1)-(A-1)*(A-1) = (A-1)*(A*A+A+A)*(A-1) by noncomm_ring]
    exact (ha.isSelfAdjoint.sub (IsStarProjection.one B).isSelfAdjoint).conjugate_nonneg hp
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change sq τ _ ≤ sq τ _
  rw [sq_trace,sq_trace]
  exact (Complex.le_def.mp (τ.monotone hle)).1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma polar_factor (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0) (X : M.toStarSubalgebra) :
    ∃ u : M.toStarSubalgebra, star u*u=1 ∧ u*star u=1 ∧
      ‖τ.toPreGNS (X-u)‖ ≤ ‖τ.toPreGNS (star X*X-1)‖ := by
  obtain ⟨v,hv,hi,_,ht⟩ := polar_supported M X
  let V : PartialIsometry M := ⟨v,by rw [hi,ht]⟩
  obtain ⟨u,hU,hU',hu⟩ := complete_partial M hfactor τ htr hfaith V
  have h : V.initial*CFC.abs X=CFC.abs X := by
    change star v*v*_ = _
    rw [hi,← support_abs,support_mul]
  refine ⟨u,hU,hU',polar_bound τ (A := CFC.abs X) (CFC.sqrt_nonneg _) hU ?_⟩
  calc
    _ = u * (V.initial * CFC.abs X) := by rw [h]
    _ = X := by rw [← mul_assoc,hu]; exact hv

lemma sign_factor (M : VonNeumannAlgebra H) (Y : M.toStarSubalgebra) (hy : IsSelfAdjoint Y) :
    ∃ P : M.toStarSubalgebra, IsStarProjection P ∧
      reflect P * (Y⁺+Y⁻) = Y := by
  let R := support M Y⁻
  have hp : Y⁺*R=0 := by
    apply Subtype.ext
    exact OperatorSupport.mul_support_zero ((Y⁺ : M.toStarSubalgebra) : H →L[ℂ] H)
      ((Y⁻ : M.toStarSubalgebra) : H →L[ℂ] H) (congrArg Subtype.val (CFC.posPart_mul_negPart Y))
  have hr : IsStarProjection R := support_isProjection _ _
  have hp' : R*Y⁺=0 := by
    simpa only [star_mul,hr.isSelfAdjoint.star_eq,(CFC.posPart_nonneg Y).isSelfAdjoint.star_eq,
      star_zero] using congrArg star hp
  have hn : R*Y⁻=Y⁻ := support_mul M _
  refine ⟨1-R,hr.one_sub,?_⟩
  rw [reflect,sub_mul,one_mul,smul_mul_assoc,sub_mul,one_mul,mul_add,hp',hn]
  calc
    _ = Y⁺-Y⁻ := by module
    _ = Y := CFC.posPart_sub_negPart Y hy

lemma round_factor (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (X : M.toStarSubalgebra) (hx : 0 ≤ X) :
    ∃ P : M.toStarSubalgebra, IsStarProjection P ∧
      ‖τ.toPreGNS (X-P)‖ ≤ 2*‖τ.toPreGNS (X*X-X)‖ := by
  have h : IsSelfAdjoint (reflect X) := by
    simp only [IsSelfAdjoint,reflect,star_sub,star_smul,star_trivial,hx.isSelfAdjoint.star_eq,star_one]
  obtain ⟨P,hp,he⟩ := sign_factor M (reflect X) h
  have hu : star (reflect P)*reflect P = 1 := by rw [(reflect_adj hp).star_eq,reflect_sq hp]
  have hn := polar_bound τ (add_nonneg (CFC.posPart_nonneg _) (CFC.negPart_nonneg _)) hu he
  rw [h.star_eq,show reflect X-reflect P=(2:ℝ) • (X-P) by unfold reflect; module,
      show reflect X*reflect X-1=(4:ℝ) • (X*X-X) by
        simp only [reflect,sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm]
        module,
      norm_real_smul τ _ (by norm_num : (0:ℝ) ≤ 2),
      norm_real_smul τ _ (by norm_num : (0:ℝ) ≤ 4)] at hn
  exact ⟨P,hp,by linarith⟩

theorem repairable_factor (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0) : Repairable τ :=
  ⟨htr,round_factor M τ,polar_factor M hfactor τ htr hfaith,
    compare_factor M hfactor τ htr hfaith⟩

end SynchronousBinary.Tsirelson.Rigid.LinearRepair
