import SynchronousBinary.Shared.Projections.CornerRepresentation
import SynchronousBinary.Shared.Traces.VectorTraceDefinitions
import SynchronousBinary.Definitions.Normality
import SynchronousBinary.Shared.Traces.VonNeumannPositiveLimits

/-! Zero extension preserves directed positive suprema by strong convergence.
Consequently a normal trace restricts to a normal normalized corner trace. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.OperatorCorner
open ProjectionCorner VonNeumannProjection
open scoped ComplexOrder Topology
open Filter
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem represented_embedding (M : VonNeumannAlgebra H) (L : M.toStarSubalgebra)
    (hL : IsStarProjection L) (K : Submodule ℂ H) [CompleteSpace K]
    (N : VonNeumannAlgebra K) (Ψ : Corner L hL ≃⋆ₐ[ℂ] N.toStarSubalgebra)
    (hΨ : ∀ a, extend K (Ψ a:K →L[ℂ] K)=((a:M.toStarSubalgebra):H →L[ℂ] H)) :
    ∃ f : N.toStarSubalgebra →ₚ[ℂ] M.toStarSubalgebra,
      (∀ a, f (Ψ a)=(a:M.toStarSubalgebra)) ∧
      (∀ b, (f b:H →L[ℂ] H)=extend K (b:K →L[ℂ] K)) := by
  let j : N.toStarSubalgebra →⋆ₙₐ[ℂ] M.toStarSubalgebra :=
    (NonUnitalStarSubalgebraClass.subtype (ProjectionCorner.starSubalgebra L hL)).comp
      Ψ.symm.toNonUnitalStarAlgHom
  have hj (b : N.toStarSubalgebra) : 0≤j (star b*b) := by
    rw [map_mul,map_star]
    exact star_mul_self_nonneg _
  let jlin : N.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra :=
    { toFun := j, map_add' := map_add j, map_smul' := fun c a => map_smul j c a }
  let f : N.toStarSubalgebra →ₚ[ℂ] M.toStarSubalgebra := PositiveLinearMap.mk₀ jlin (by
    intro b hb
    rw [StarOrderedRing.nonneg_iff] at hb
    induction hb using AddSubmonoid.closure_induction with
    | mem b hb => obtain ⟨a,rfl⟩ := hb; exact hj a
    | zero => simp
    | add b c _ _ hb hc => simpa only [map_add] using add_nonneg hb hc)
  refine ⟨f,?_,?_⟩
  · intro a
    change (Ψ.symm (Ψ a):M.toStarSubalgebra)=(a:M.toStarSubalgebra)
    rw [Ψ.symm_apply_apply]
  · intro b
    change ((Ψ.symm b:M.toStarSubalgebra):H →L[ℂ] H)=extend K (b:K →L[ℂ] K)
    simpa only [Ψ.apply_symm_apply] using (hΨ (Ψ.symm b)).symm

theorem normal_positive_of_zero_extension (M : VonNeumannAlgebra H)
    (K : Submodule ℂ H) [CompleteSpace K] (N : VonNeumannAlgebra K)
    (f : N.toStarSubalgebra →ₚ[ℂ] M.toStarSubalgebra)
    (hf : ∀ b, (f b:H →L[ℂ] H)=extend K (b:K →L[ℂ] K))
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (hτ : NormalOnPositive M τ)
    (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (c : ℝ) (hc : 0≤c)
    (hρ : ∀ b, ρ b=(c:ℂ)*τ (f b)) : NormalOnPositive N ρ := by
  intro s hs hd hp S hS
  letI : Nonempty s := hs.to_subtype
  letI : IsDirectedOrder s := hd.isDirectedOrder
  have hb (a : s) : ‖a.val‖≤‖S‖ :=
    CStarAlgebra.norm_le_norm_of_nonneg_of_le (hp a.val a.property) (hS.1 a.property)
  obtain ⟨U,_,hU,hl⟩ := bounded_positive_strong_supremum N
    (fun a : s => a.val) (fun a => hp a.val a.property) (fun _ _ h => h)
    ‖S‖ (norm_nonneg _) hb
  have hr : Set.range (fun a : s => a.val)=s := Subtype.range_coe
  rw [hr] at hU
  have he : U=S := hU.unique hS
  rw [he] at hl
  have hlf (x : H) : Tendsto (fun a : s => (f a.val:H →L[ℂ] H) x) atTop
      (𝓝 ((f S:H →L[ℂ] H) x)) := by
    simp only [hf,extend,ContinuousLinearMap.comp_apply]
    exact K.subtypeL.continuous.continuousAt.tendsto.comp (hl (K.orthogonalProjectionOnto x))
  have hL := PositiveOperator.strong_limit_isLUB
    (fun a : s => (f a.val:H →L[ℂ] H)) (fun _ _ h => f.monotone h)
    (f S:H →L[ℂ] H) hlf
  have hLM : IsLUB (f '' s) (f S) := by
    constructor
    · rintro _ ⟨a,ha,rfl⟩
      exact hL.1 ⟨⟨a,ha⟩,rfl⟩
    · intro b hb
      exact hL.2 (fun _ ⟨a,ha⟩ => ha ▸ hb ⟨a.val,a.property,rfl⟩)
  have hnormal := hτ (f '' s) (hs.image f) (by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    obtain ⟨d,hd,had,hbd⟩ := hd a ha b hb
    exact ⟨f d,⟨d,hd,rfl⟩,f.monotone had,f.monotone hbd⟩) (by
    rintro _ ⟨a,ha,rfl⟩
    exact f.map_nonneg (hp a ha)) (f S) hLM
  have hscaled := hnormal.mul_left hc
  simpa only [Set.image_image,Function.comp_def,hρ,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] using hscaled

end SynchronousBinary.OperatorCorner
