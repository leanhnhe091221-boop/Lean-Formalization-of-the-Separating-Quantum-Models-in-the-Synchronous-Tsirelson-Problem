import SynchronousBinary.Tsirelson.ScalarMaps
import SynchronousBinary.Tsirelson.EmbeddingAmplification
import SynchronousBinary.MatrixReindexStar
import SynchronousBinary.CornerNormality

/-! ## Closure under corner and amplification in the tracial class -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace

open scoped ComplexOrder
open VonNeumannProjection ProjectionCorner OperatorCorner

structure Model where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [closed : CompleteSpace H]
  M : VonNeumannAlgebra H
  τ : M.toStarSubalgebra →ₚ[ℂ] ℂ
  unit : τ 1 = 1
  tr : ∀ a b, τ (a*b) = τ (b*a)
  faithful : ∀ a, τ (star a*a) = 0 → a = 0
  normal : NormalOnPositive M τ

attribute [instance] Model.normed Model.inner Model.closed

abbrev Model.A (N : Model) := N.M.toStarSubalgebra
abbrev Model.real (N : Model) : N.A →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp (N.τ.toLinearMap.restrictScalars ℝ)

lemma Model.cyc (N : Model) (a b : N.A) : N.real (a*b) = N.real (b*a) :=
  congrArg Complex.re (N.tr _ _)

lemma Model.one (N : Model) : N.real 1 = 1 := by
  change (N.τ 1).re = 1
  rw [N.unit,Complex.one_re]

structure CornerView (N T : Model) (p : N.A) where
  incl : T.A →⋆ₙₐ[ℂ] N.A
  unit : incl 1 = p
  inj : Function.Injective incl
  onto : ∀ x, p * x * p = x → ∃ y, incl y = x
  trace : ∀ y, N.τ (incl y) = N.τ p * T.τ y

lemma CornerView.real_trace {N T : Model} {p : N.A} (f : CornerView N T p)
    (hp : IsStarProjection p) (y : T.A) : N.real (f.incl y) = N.real p * T.real y := by
  change (N.τ (f.incl y)).re = (N.τ p).re * (T.τ y).re
  rw [f.trace,Complex.mul_re,← (Complex.nonneg_iff.mp (N.τ.map_nonneg hp.nonneg)).2,
    zero_mul,sub_zero]

def HasCorners (C : Model → Prop) : Prop :=
  ∀ N, C N → ∀ p : N.A, IsStarProjection p → 0 < N.real p →
    ∃ T, C T ∧ Nonempty (CornerView N T p)

def HasAmplifications (C : Model → Prop) : Prop :=
  ∀ N, C N → ∀ k : ℕ, 0 < k →
    ∃ (T : Model) (φ : Matrix (Fin k) (Fin k) N.A →⋆ₐ[ℂ] T.A), C T ∧
      ∀ X, (k : ℂ) * T.τ (φ X) = ∑ i, N.τ (X i i)

def Tracial : Model → Prop := fun _ => True

lemma corner_properties {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
    (N : Model) (j : A →⋆ₙₐ[ℂ] N.A) (inj : Function.Injective j)
    (ρ : A → ℂ) (b : ℂ) (bc : b ≠ 0) (val : ∀ x, ρ x = b⁻¹ * N.τ (j x)) :
    (∀ x y, ρ (x*y) = ρ (y*x)) ∧ (∀ x, ρ (star x*x) = 0 → x = 0) := by
  constructor
  · intro x y
    rw [val,val,map_mul j,map_mul j,N.tr]
  · intro x hx
    rw [val,map_mul j,map_star j] at hx
    apply inj
    rw [map_zero]
    exact N.faithful _ ((mul_eq_zero.mp hx).resolve_left (inv_ne_zero bc))

lemma corner_model_aux (N : Model) (p : N.A) (hp : IsStarProjection p) (h : 0 < N.real p)
    (K : Submodule ℂ N.H) [CompleteSpace K] (M : VonNeumannAlgebra K)
    (f : M.toStarSubalgebra →ₚ[ℂ] N.A)
    (ext : ∀ b, (f b : N.H →L[ℂ] N.H) = extend K (b : K →L[ℂ] K))
    (j : M.toStarSubalgebra →⋆ₙₐ[ℂ] N.A) (eq : ∀ x, f x = j x)
    (u : j 1 = p) (inj : Function.Injective j)
    (onto : ∀ x, p*x*p=x → ∃ y, j y = x) :
    ∃ T, Tracial T ∧ Nonempty (CornerView N T p) := by
  let b := N.real p
  have hb : 0 < b := h
  have tp : N.τ p = (b : ℂ) := by
    exact Complex.ext rfl (Complex.nonneg_iff.mp (N.τ.map_nonneg hp.nonneg)).2.symm
  have bc : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  let ρ : M.toStarSubalgebra →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀ (((b⁻¹ : ℝ) : ℂ) • (N.τ.toLinearMap.comp f.toLinearMap))
      (fun x hx => mul_nonneg (by positivity) (N.τ.map_nonneg (f.map_nonneg hx)))
  have normal := normal_positive_of_zero_extension N.M K M f ext N.τ N.normal ρ b⁻¹
    (inv_nonneg.mpr hb.le) (fun _ => rfl)
  have val (x) : ρ x = (b : ℂ)⁻¹ * N.τ (j x) := by
    rw [← Complex.ofReal_inv,← eq]
    rfl
  have unit : ρ 1 = 1 := by rw [val,u,tp,inv_mul_cancel₀ bc]
  obtain ⟨tr,faithful⟩ := corner_properties N j inj ρ _ bc val
  let T : Model := ⟨K,M,ρ,unit,tr,faithful,normal⟩
  refine ⟨T,trivial,⟨j,u,inj,onto,?_⟩⟩
  intro y
  change N.τ (j y) = N.τ p * ρ y
  rw [val,tp,mul_inv_cancel_left₀ bc]


set_option maxHeartbeats 3000000 in
theorem tracial_corners : HasCorners Tracial := by
  intro N _ p hp h
  let K := (p : N.H →L[ℂ] N.H).range.topologicalClosure
  obtain ⟨M,Ψ,_,hΨ⟩ := exists_von_neumann_corner N.M p hp
  obtain ⟨f,hf,ext⟩ := represented_embedding N.M p hp K M Ψ hΨ
  let j : M.toStarSubalgebra →⋆ₙₐ[ℂ] N.A :=
    (NonUnitalStarSubalgebraClass.subtype (ProjectionCorner.starSubalgebra p hp)).comp
      Ψ.symm.toNonUnitalStarAlgHom
  have eq (x) : f x = j x := by
    exact (congrArg f (Ψ.apply_symm_apply x).symm).trans (hf (Ψ.symm x))
  have u : j 1 = p := by
    exact congrArg (fun a : Corner p hp => (a : N.A)) (map_one Ψ.symm)
  have inj : Function.Injective j := fun _ _ h => Ψ.symm.injective (Subtype.ext h)
  have onto (x : N.A) (hx : p*x*p=x) : ∃ y, j y = x := by
    let z : Corner p hp := ⟨x,⟨x,hx⟩⟩
    refine ⟨Ψ z,?_⟩
    exact congrArg (fun a : Corner p hp => (a : N.A)) (Ψ.symm_apply_apply z)
  exact corner_model_aux N p hp h K M f ext j eq u inj onto

theorem tracial_amplifications : HasAmplifications Tracial := by
  intro N _ k hk
  obtain ⟨G,gn,gi,gc,V,θ,q,h1,tr,faithful,normal,_,diag⟩ :=
    amplification_model N.M N.τ N.unit N.tr N.faithful N.normal k hk
  let T : Model := ⟨G,V,θ,h1,tr,faithful,normal⟩
  refine ⟨T,q.symm.toStarAlgHom,trivial,fun X => ?_⟩
  change (k : ℂ) * θ (q.symm X) = ∑ i, N.τ (X i i)
  simpa only [q.apply_symm_apply] using diag (q.symm X)

end SynchronousBinary.Tsirelson.ScalarTrace
