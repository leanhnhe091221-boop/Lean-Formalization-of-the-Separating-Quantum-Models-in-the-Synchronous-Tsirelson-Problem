import SynchronousBinary.Shared.Traces.VonNeumannEquivTraceStructure
import SynchronousBinary.Shared.Traces.VonNeumannAmplification
import SynchronousBinary.Shared.Analysis.RepresentedAmplifiedTrace

/-! A rigidity coordinate equivalence supplies the structural trace hypotheses
on the actual canonical competing amplification. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.MatrixSpectral
open HilbertMatrix VonNeumannProjection
open scoped ComplexOrder
variable {H K I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable [Fintype I] [DecidableEq I]

theorem canonical_amplification_trace_structure
    (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
    (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Matrix I I N.toStarSubalgebra)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (d : ℝ) (hd : 0<d)
    (htrace : ∀ a, τ a=1/(d:ℂ)*(∑ i, ρ (Φ a i i)))
    (hf : ∀ a, τ (star a*a)=0 → a=0) (hn : NormalOnPositive M τ) (hM : Diffuse M) :
    let Ψ := amplificationEquiv (I := I) N
    let F := Φ.trans Ψ
    let U := representedTrace Ψ ρ
    (∀ a, U (F a)=(d:ℂ)*τ a) ∧
    (∀ a, U (star a*a)=0 → a=0) ∧ Diffuse (amplification (I := I) N) ∧
      NormalOnPositive (amplification (I := I) N) U ∧
      NormalOnProjections (amplification (I := I) N) U := by
  let Ψ := amplificationEquiv (I := I) N
  let F := Φ.trans Ψ
  let U := representedTrace Ψ ρ
  have ht (a) : U (F a)=(d:ℂ)*τ a := by
    change representedTrace Ψ ρ (Ψ (Φ a))=_
    rw [representedTrace_map,htrace]
    have hd' : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
    field_simp
  have hnormal := normal_positive_of_scaled_starEquiv F τ U d hd ht hn
  exact ⟨ht,faithful_of_scaled_starEquiv F τ U d hd ht hf,
    diffuse_of_starEquiv F hM,hnormal,
    positive_normality_implies_projection_normality _ U hnormal⟩

theorem scaled_starEquiv_moments {J : Type*}
    {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    {C : Type*} [Ring C] [Algebra ℂ C]
    (F : A ≃⋆ₐ[ℂ] B) (τ : A →ₗ[ℂ] ℂ) (U : B →ₗ[ℂ] ℂ) (T : C →ₗ[ℂ] ℂ)
    (d : ℝ) (hd : 0<d) (htrace : ∀ a, U (F a)=(d:ℂ)*τ a)
    (P : J → A) (Q : J → C)
    (hmatch : ∀ i j, τ (P i*P j)=1/(d:ℂ)*T (Q i*Q j)) :
    ∀ i j, U (F (P i)*F (P j))=T (Q i*Q j) := by
  intro i j
  rw [←map_mul F,htrace,hmatch]
  have hd' : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  field_simp

end SynchronousBinary.MatrixSpectral
