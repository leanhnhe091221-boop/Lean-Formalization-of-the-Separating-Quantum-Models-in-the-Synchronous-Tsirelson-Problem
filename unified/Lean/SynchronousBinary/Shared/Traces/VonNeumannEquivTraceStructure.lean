import SynchronousBinary.Shared.Traces.VonNeumannPositiveNormality
import SynchronousBinary.Shared.Traces.VonNeumannCStarOrder
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Algebra.Order.Field.Basic

/-! Faithfulness, diffuseness and order normality survive a star algebra
equivalence and a positive rescaling of the trace. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.VonNeumannProjection
open scoped ComplexOrder
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

theorem diffuse_of_starEquiv (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)
    (hM : Diffuse M) : Diffuse N := by
  intro P hP hne
  obtain ⟨Q,hQ,hQP,hQ0,hQne⟩ := hM (Φ.symm P) (hP.map Φ.symm)
    (by intro h; apply hne; simpa only [Φ.apply_symm_apply,map_zero] using congrArg Φ h)
  refine ⟨Φ Q,hQ.map Φ,?_,?_,?_⟩
  · simpa only [Φ.apply_symm_apply] using OrderHomClass.monotone Φ hQP
  · intro h
    apply hQ0
    simpa only [Φ.symm_apply_apply,map_zero] using congrArg Φ.symm h
  · intro h
    apply hQne
    simpa only [Φ.symm_apply_apply] using congrArg Φ.symm h

theorem faithful_of_scaled_starEquiv (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (σ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (c : ℝ) (hc : 0<c) (htrace : ∀ a, σ (Φ a)=(c:ℂ)*τ a)
    (hf : ∀ a, τ (star a*a)=0 → a=0) : ∀ a, σ (star a*a)=0 → a=0 := by
  intro a ha
  have hz : (c:ℂ)*τ (star (Φ.symm a)*Φ.symm a)=0 := by
    rw [←htrace,map_mul Φ,map_star Φ,Φ.apply_symm_apply,ha]
  have hc' : (c:ℂ)≠0 := by exact_mod_cast hc.ne'
  have he := hf (Φ.symm a) ((mul_eq_zero.mp hz).resolve_left hc')
  simpa only [Φ.apply_symm_apply,map_zero] using congrArg Φ he

theorem normal_positive_of_scaled_starEquiv (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (σ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (c : ℝ) (hc : 0<c) (htrace : ∀ a, σ (Φ a)=(c:ℂ)*τ a)
    (hn : NormalOnPositive M τ) : NormalOnPositive N σ := by
  let E : M.toStarSubalgebra ≃o N.toStarSubalgebra :=
    { toEquiv := Φ.toEquiv, map_rel_iff' := by intro a b; exact map_le_map_iff Φ }
  have hr (b : N.toStarSubalgebra) : (σ b).re=c*(τ (Φ.symm b)).re := by
    have h := htrace (Φ.symm b)
    rw [Φ.apply_symm_apply] at h
    rw [h]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  intro s hs hd hp S hS
  have hdir : DirectedOn (· ≤ ·) (Φ.symm '' s) := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    obtain ⟨d,hd,had,hbd⟩ := hd a ha b hb
    exact ⟨Φ.symm d,⟨d,hd,rfl⟩,OrderHomClass.monotone Φ.symm had,OrderHomClass.monotone Φ.symm hbd⟩
  have hpos : ∀ a∈Φ.symm '' s, 0≤a := by
    rintro _ ⟨a,ha,rfl⟩
    simpa only [map_zero] using OrderHomClass.monotone Φ.symm (hp a ha)
  have hL : IsLUB (Φ.symm '' s) (Φ.symm S) := E.symm.isLUB_image'.mpr hS
  have h := (hn _ (hs.image _) hdir hpos _ hL).mul_left hc.le
  simpa only [Set.image_image,Function.comp_def,←hr] using h

end SynchronousBinary.VonNeumannProjection
