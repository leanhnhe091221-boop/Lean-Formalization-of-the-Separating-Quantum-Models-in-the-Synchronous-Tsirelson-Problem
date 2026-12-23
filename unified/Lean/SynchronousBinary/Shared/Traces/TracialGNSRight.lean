import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

/-! The right action associated with an actual positive tracial functional. -/

noncomputable section
open scoped ComplexOrder InnerProductSpace
open ContinuousLinearMap UniformSpace Completion
namespace SynchronousBinary.TracialGNS

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a * b) = τ (b * a))

include htr in
lemma preGNS_norm_star (a : A) : ‖τ.toPreGNS (star a)‖ = ‖τ.toPreGNS a‖ := by
  simp only [PositiveLinearMap.preGNS_norm_def, PositiveLinearMap.ofPreGNS_toPreGNS,
    star_star, htr a (star a)]

include htr in
lemma preGNS_norm_mul_right (a x : A) :
    ‖τ.toPreGNS (x * a)‖ ≤ ‖a‖ * ‖τ.toPreGNS x‖ := by
  calc
    ‖τ.toPreGNS (x * a)‖ = ‖τ.toPreGNS (star a * star x)‖ := by
      rw [← star_mul, preGNS_norm_star τ htr]
    _ = ‖τ.leftMulMapPreGNS (star a) (τ.toPreGNS (star x))‖ := by simp
    _ ≤ ‖star a‖ * ‖τ.toPreGNS (star x)‖ := by
      exact (τ.leftMulMapPreGNS (star a)).le_of_opNorm_le
        (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _) _
    _ = ‖a‖ * ‖τ.toPreGNS x‖ := by rw [norm_star, preGNS_norm_star τ htr]

@[simps!]
def rightMulPreGNS (a : A) : τ.PreGNS →L[ℂ] τ.PreGNS :=
  (τ.toPreGNS.toLinearMap ∘ₗ (LinearMap.mul ℂ A).flip a ∘ₗ τ.ofPreGNS.toLinearMap).mkContinuous
    ‖a‖ (fun x => preGNS_norm_mul_right τ htr a (τ.ofPreGNS x))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Right multiplication is a representation of the opposite algebra. -/
def rightRepresentation : Aᵐᵒᵖ →⋆ₐ[ℂ] (τ.GNS →L[ℂ] τ.GNS) where
  toFun a := (rightMulPreGNS τ htr a.unop).completion
  map_one' := by
    ext x
    induction x using induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x => simp
  map_zero' := by
    ext x
    induction x using induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x => simp [Completion.coe_zero]
  map_add' a b := by
    ext x
    induction x using induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x => simp [mul_add, Completion.coe_add]
  map_mul' a b := by
    ext x
    induction x using induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x => simp [mul_assoc]
  commutes' z := by
    ext x
    induction x using induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x => simp [Algebra.algebraMap_eq_smul_one, Completion.coe_smul]
  map_star' a := by
    refine (eq_adjoint_iff _ _).mpr ?_
    intro x y
    induction x, y using induction_on₂ with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x y =>
      simp only [MulOpposite.unop_star, ContinuousLinearMap.completion_apply_coe,
        rightMulPreGNS_apply, Completion.inner_coe, PositiveLinearMap.preGNS_inner_def,
        PositiveLinearMap.ofPreGNS_toPreGNS, star_mul, star_star]
      rw [mul_assoc, htr, mul_assoc]

@[simp]
lemma rightRepresentation_apply_coe (a : Aᵐᵒᵖ) (x : τ.PreGNS) :
    rightRepresentation τ htr a (x : τ.GNS) =
      (τ.toPreGNS (τ.ofPreGNS x * a.unop) : τ.GNS) := by
  simp [rightRepresentation]

include htr in
lemma left_right_commute (a : A) (b : Aᵐᵒᵖ) :
    Commute (τ.gnsStarAlgHom a) (rightRepresentation τ htr b) := by
  apply ContinuousLinearMap.ext
  intro x
  induction x using induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih x => simp [PositiveLinearMap.gnsStarAlgHom, mul_assoc]

/-- The vector corresponding to the unit of the original algebra. -/
def vacuum : τ.GNS := (τ.toPreGNS 1 : τ.GNS)

@[simp]
lemma left_vacuum (a : A) :
    τ.gnsStarAlgHom a (vacuum τ) = (τ.toPreGNS a : τ.GNS) := by
  simp [vacuum, PositiveLinearMap.gnsStarAlgHom]

@[simp]
lemma right_vacuum (a : Aᵐᵒᵖ) :
    rightRepresentation τ htr a (vacuum τ) = (τ.toPreGNS a.unop : τ.GNS) := by
  simp [vacuum]

lemma vacuum_norm (hτ : τ 1 = 1) : ‖vacuum τ‖ = 1 := by
  simp [vacuum, PositiveLinearMap.preGNS_norm_def, hτ]

lemma vacuum_inner_left_right (a : A) (b : Aᵐᵒᵖ) :
    ⟪vacuum τ, (τ.gnsStarAlgHom a * rightRepresentation τ htr b) (vacuum τ)⟫_ℂ =
      τ (a * b.unop) := by
  simp [vacuum, PositiveLinearMap.gnsStarAlgHom, PositiveLinearMap.preGNS_inner_def]

lemma coe_preGNS_eq_zero (hfaith : ∀ a, τ (star a * a) = 0 → a = 0) (a : A)
    (ha : (τ.toPreGNS a : τ.GNS) = 0) : a = 0 := by
  apply hfaith
  have hn : ‖τ.toPreGNS a‖ = 0 := by
    rw [← Completion.norm_coe, ha, norm_zero]
  have hs := τ.preGNS_norm_sq (τ.toPreGNS a)
  simpa [hn] using hs.symm

lemma left_injective (hfaith : ∀ a, τ (star a * a) = 0 → a = 0) :
    Function.Injective τ.gnsStarAlgHom := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  apply coe_preGNS_eq_zero τ hfaith a
  have h := congrArg (fun T : τ.GNS →L[ℂ] τ.GNS => T (vacuum τ)) ha
  change τ.gnsStarAlgHom a (vacuum τ) = 0 at h
  rwa [left_vacuum] at h

lemma right_injective (hfaith : ∀ a, τ (star a * a) = 0 → a = 0) :
    Function.Injective (rightRepresentation τ htr) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  apply MulOpposite.unop_injective
  change a.unop = 0
  apply coe_preGNS_eq_zero τ hfaith a.unop
  have h := congrArg (fun T : τ.GNS →L[ℂ] τ.GNS => T (vacuum τ)) ha
  simpa using h

end SynchronousBinary.TracialGNS
