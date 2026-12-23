import SynchronousBinary.Shared.Traces.VectorTraceDefinitions
import SynchronousBinary.Definitions.Normality
import SynchronousBinary.Shared.Traces.VonNeumannPositiveLimits
import SynchronousBinary.Shared.Traces.VonNeumannVectorTrace

/-! Vector functionals preserve directed positive operator suprema, not only projection suprema. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.VonNeumannProjection
open scoped ComplexOrder Topology
open Filter
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem normal_positive_of_vector (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (Ω : H) (hτ : ∀ T, τ T=inner ℂ Ω ((T : H →L[ℂ] H) Ω)) : NormalOnPositive M τ := by
  intro s hs hd hp S hS
  letI : Nonempty s := hs.to_subtype
  letI : IsDirectedOrder s := hd.isDirectedOrder
  have hb (T : s) : ‖T.val‖≤‖S‖ :=
    CStarAlgebra.norm_le_norm_of_nonneg_of_le
      (show 0≤(T.val : H →L[ℂ] H) from hp T.val T.property) (hS.1 T.property)
  obtain ⟨U,_,hU,hl⟩ := bounded_positive_strong_supremum M
    (fun T : s => T.val) (fun T => hp T.val T.property) (fun _ _ h => h) ‖S‖ (norm_nonneg S) hb
  have hr : Set.range (fun T : s => T.val)=s := by
    ext T
    exact ⟨fun ⟨U,hU⟩ => hU ▸ U.property,fun hT => ⟨⟨T,hT⟩,rfl⟩⟩
  rw [hr] at hU
  have he : U=S := hU.unique hS
  rw [he] at hl
  have hm : Monotone (fun T : s => (τ T.val).re) := by
    intro T U h
    exact (Complex.le_def.mp (τ.monotone h)).1
  have ht : Tendsto (fun T : s => (τ T.val).re) atTop (𝓝 (τ S).re) := by
    simp only [hτ]
    exact (Complex.continuous_re.comp (continuous_const.inner continuous_id)).continuousAt.tendsto.comp
      (hl Ω)
  have hset : Set.range (fun T : s => (τ T.val).re)=((fun T => (τ T).re) '' s) := by
    ext r
    exact ⟨fun ⟨T,hT⟩ => ⟨T.val,T.property,hT⟩,fun ⟨T,hT,hr⟩ => ⟨⟨T,hT⟩,hr⟩⟩
  rw [←hset]
  exact isLUB_of_tendsto_atTop hm ht

theorem vectorTrace_normal_positive (M : VonNeumannAlgebra H) (Ω : H) :
    NormalOnPositive M (vectorTrace M Ω) := normal_positive_of_vector M _ Ω (fun _ => rfl)

theorem positive_normality_implies_projection_normality (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (hτ : NormalOnPositive M τ) : NormalOnProjections M τ := by
  intro s hs hd
  letI : Nonempty s := hs.to_subtype
  letI : IsDirectedOrder s := hd.isDirectedOrder
  let T : s → M.toStarSubalgebra := fun P => P.val.val
  have hL := PositiveOperator.strong_limit_isLUB (fun P : s => (T P : H →L[ℂ] H))
    (fun _ _ h => h) ((join M s).val : H →L[ℂ] H) (join_strong_limit M s)
  have hLM : IsLUB (Set.range T) (join M s).val :=
    ⟨fun _ ⟨P,hP⟩ => hP ▸ hL.1 ⟨P,rfl⟩,
      fun U hU => hL.2 (fun _ ⟨P,hP⟩ => hP ▸ hU ⟨P,rfl⟩)⟩
  have hr : Set.range T=(fun P : Projection M => P.val) '' s := by
    ext X
    exact ⟨fun ⟨P,hP⟩ => ⟨P.val,P.property,hP⟩,fun ⟨P,hP,hX⟩ => ⟨⟨P,hP⟩,hX⟩⟩
  rw [hr] at hLM
  have hh := hτ ((fun P : Projection M => P.val) '' s) (hs.image _) (by
    rintro _ ⟨P,hP,rfl⟩ _ ⟨Q,hQ,rfl⟩
    obtain ⟨R,hR,hPR,hQR⟩ := hd P hP Q hQ
    exact ⟨R.val,⟨R,hR,rfl⟩,hPR,hQR⟩) (by
      rintro _ ⟨P,_,rfl⟩
      exact (P.property.map M.toStarSubalgebra.subtype).nonneg) (join M s).val hLM
  simpa only [Set.image_image,Function.comp_def] using hh

end SynchronousBinary.VonNeumannProjection
