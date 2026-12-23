import SynchronousBinary.Shared.Traces.VectorTraceDefinitions
import SynchronousBinary.Shared.Traces.VonNeumannProjectionLimits

/-! The vector functional is normal. A cyclic commutant orbit makes it faithful;
cyclicity of the functional itself (the trace property) is not asserted here. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.VonNeumannProjection
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

@[simp] lemma vectorTrace_apply (M : VonNeumannAlgebra H) (Ω : H) (T : M.toStarSubalgebra) :
    vectorTrace M Ω T=inner ℂ Ω ((T : H →L[ℂ] H) Ω) := rfl

lemma vectorTrace_one (M : VonNeumannAlgebra H) (Ω : H) :
    vectorTrace M Ω 1=((‖Ω‖^2 : ℝ) : ℂ) := by
  change inner ℂ Ω Ω=((‖Ω‖^2 : ℝ) : ℂ)
  rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

lemma vectorTrace_star_mul (M : VonNeumannAlgebra H) (Ω : H) (T : M.toStarSubalgebra) :
    vectorTrace M Ω (star T*T)=inner ℂ ((T : H →L[ℂ] H) Ω) ((T : H →L[ℂ] H) Ω) := by
  change inner ℂ Ω ((T : H →L[ℂ] H).adjoint ((T : H →L[ℂ] H) Ω))=_
  exact (T : H →L[ℂ] H).adjoint_inner_right _ _

lemma vectorTrace_normal (M : VonNeumannAlgebra H) (Ω : H) :
    NormalOnProjections M (vectorTrace M Ω) := normal_of_vector M _ Ω (fun _ => rfl)

lemma vectorTrace_faithful (M : VonNeumannAlgebra H) (Ω : H)
    (hcyclic : DenseRange (fun T : M.commutant.toStarSubalgebra => (T : H →L[ℂ] H) Ω))
    (T : M.toStarSubalgebra) (hzero : vectorTrace M Ω (star T*T)=0) : T=0 := by
  have hz : (T : H →L[ℂ] H) Ω=0 := by
    rw [vectorTrace_star_mul,inner_self_eq_zero] at hzero
    exact hzero
  have he : (fun u => (T : H →L[ℂ] H) u)=(fun _ : H => (0 : H)) :=
    hcyclic.equalizer (by fun_prop) (by fun_prop) (by
      funext S
      change (T : H →L[ℂ] H) ((S : H →L[ℂ] H) Ω)=0
      have hc := VonNeumannAlgebra.mem_commutant_iff.mp S.property (T : H →L[ℂ] H) T.property
      have ha := congrArg (fun X : H →L[ℂ] H => X Ω) hc
      change (T : H →L[ℂ] H) ((S : H →L[ℂ] H) Ω)=
        (S : H →L[ℂ] H) ((T : H →L[ℂ] H) Ω) at ha
      simpa only [hz,map_zero] using ha)
  apply Subtype.ext
  exact ContinuousLinearMap.ext (congrFun he)

theorem vector_functional_normal_faithful (M : VonNeumannAlgebra H) (Ω : H)
    (hcyclic : DenseRange (fun T : M.commutant.toStarSubalgebra => (T : H →L[ℂ] H) Ω)) :
    NormalOnProjections M (vectorTrace M Ω) ∧
      (∀ T : M.toStarSubalgebra, vectorTrace M Ω (star T*T)=0 → T=0) ∧
      vectorTrace M Ω 1=((‖Ω‖^2 : ℝ) : ℂ) :=
  ⟨vectorTrace_normal M Ω,vectorTrace_faithful M Ω hcyclic,vectorTrace_one M Ω⟩

end SynchronousBinary.VonNeumannProjection
