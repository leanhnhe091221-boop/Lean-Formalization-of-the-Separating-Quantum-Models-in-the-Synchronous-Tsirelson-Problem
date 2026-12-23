import SynchronousBinary.Shared.Traces.DiffuseTraceDefinitions
import Mathlib.Topology.Order.MonotoneConvergence

/-! Projection suprema are strong operator limits of increasing nets, and vector functionals
preserve these suprema. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.VonNeumannProjection
open scoped ComplexOrder Topology
open Filter
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma projection_range_mono (M : VonNeumannAlgebra H) (P Q : Projection M) (h : P≤Q) :
    (P.val : H →L[ℂ] H).range≤(Q.val : H →L[ℂ] H).range := by
  have he := ((P.property.map M.toStarSubalgebra.subtype).le_iff_mul_eq_right
    (Q.property.map M.toStarSubalgebra.subtype)).mp h
  rintro u ⟨v,rfl⟩
  exact ⟨(P.val : H →L[ℂ] H) v,congrArg (fun R : H →L[ℂ] H => R v) he⟩

lemma join_strong_limit (M : VonNeumannAlgebra H) (s : Set (Projection M)) (u : H) :
    Tendsto (fun P : s => (P.val.val : H →L[ℂ] H) u) atTop
      (𝓝 (((join M s).val : H →L[ℂ] H) u)) := by
  let U : s → Submodule ℂ H := fun P => (P.val.val : H →L[ℂ] H).range
  have hc (P : s) : IsClosed (U P : Set H) :=
    ContinuousLinearMap.IsIdempotentElem.isClosed_range
      (P.val.property.map M.toStarSubalgebra.subtype).isIdempotentElem
  letI (P : s) : CompleteSpace (U P) := (hc P).isComplete.completeSpace_coe
  have he (P : s) : (U P).starProjection=(P.val.val : H →L[ℂ] H) := by
    have ht := OperatorSupport.leftSupport_projection (P.val.val : H →L[ℂ] H)
      (P.val.property.map M.toStarSubalgebra.subtype)
    change (U P).topologicalClosure.starProjection=(P.val.val : H →L[ℂ] H) at ht
    simpa only [(hc P).submodule_topologicalClosure_eq] using ht
  have hm : Monotone U := fun P Q h => projection_range_mono M P.val Q.val h
  change Tendsto (fun P : s => (P.val.val : H →L[ℂ] H) u) atTop
    (𝓝 ((⨆ P, U P).topologicalClosure.starProjection u))
  simpa only [he] using Submodule.starProjection_tendsto_closure_iSup U hm u

theorem normal_of_vector (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (Ω : H) (hτ : ∀ T, τ T=inner ℂ Ω ((T : H →L[ℂ] H) Ω)) :
    NormalOnProjections M τ := by
  intro s hs hd
  letI : Nonempty s := hs.to_subtype
  letI : IsDirectedOrder s := hd.isDirectedOrder
  have hm : Monotone (fun P : s => (τ P.val.val).re) := by
    intro P Q h
    exact (Complex.le_def.mp (τ.monotone h)).1
  have hl : Tendsto (fun P : s => (τ P.val.val).re) atTop (𝓝 (τ (join M s).val).re) := by
    simp only [hτ]
    exact (Complex.continuous_re.comp (continuous_const.inner continuous_id)).continuousAt.tendsto.comp
      (join_strong_limit M s Ω)
  have hset : Set.range (fun P : s => (τ P.val.val).re)=
      ((fun P : Projection M => (τ P.val).re) '' s) := by
    ext r
    constructor
    · rintro ⟨P,rfl⟩
      exact ⟨P.val,P.property,rfl⟩
    · rintro ⟨P,hP,rfl⟩
      exact ⟨⟨P,hP⟩,rfl⟩
  rw [← hset]
  exact isLUB_of_tendsto_atTop hm hl

end SynchronousBinary.VonNeumannProjection
