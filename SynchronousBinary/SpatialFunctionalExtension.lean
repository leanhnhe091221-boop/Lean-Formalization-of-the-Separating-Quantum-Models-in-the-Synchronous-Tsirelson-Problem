import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.Complex.Basic

/-! A norm bound on expressions descends to their image and extends by Hahn–Banach. -/
noncomputable section
namespace SynchronousBinary.GrowthAnalysis

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem exists_contracting_extension (T : D →ₗ[ℂ] E) (f : D →ₗ[ℂ] ℂ)
    (h : ∀ x, ‖f x‖ ≤ ‖T x‖) :
    ∃ φ : E →L[ℂ] ℂ, ‖φ‖ ≤ 1 ∧ ∀ x, φ (T x) = f x := by
  have hk : LinearMap.ker T ≤ LinearMap.ker f := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [LinearMap.mem_ker.mp hx, norm_zero] using h x
  let g : LinearMap.range T →ₗ[ℂ] ℂ :=
    ((LinearMap.ker T).liftQ f hk).comp T.quotKerEquivRange.symm.toLinearMap
  have hg (x : D) : g (T.rangeRestrict x) = f x := by
    change (T.ker.liftQ f hk) (T.quotKerEquivRange.symm ⟨T x, _⟩) = f x
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hb (y : LinearMap.range T) : ‖g y‖ ≤ 1 * ‖y‖ := by
    obtain ⟨x, hx⟩ := y.property
    have he : T.rangeRestrict x = y := Subtype.ext hx
    rw [← he, hg, one_mul]
    exact h x
  let G := g.mkContinuous 1 hb
  obtain ⟨φ, hφ, hn⟩ := exists_extension_norm_eq (LinearMap.range T) G
  refine ⟨φ, hn.le.trans (LinearMap.mkContinuous_norm_le g zero_le_one hb), ?_⟩
  intro x
  exact (hφ (T.rangeRestrict x)).trans (hg x)

theorem exists_contracting_interpolation {I : Type*} [Fintype I] (v : I → E) (c : I → ℂ)
    (h : ∀ z : I → ℂ, ‖∑ j, z j * c j‖ ≤ ‖∑ j, z j • v j‖) :
    ∃ φ : E →L[ℂ] ℂ, ‖φ‖ ≤ 1 ∧ ∀ j, φ (v j) = c j := by
  classical
  let T : (I → ℂ) →ₗ[ℂ] E :=
    { toFun := fun z => ∑ j, z j • v j
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [mul_smul, Finset.smul_sum] }
  let f : (I → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun z => ∑ j, z j * c j
      map_add' := fun _ _ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [mul_assoc, Finset.mul_sum] }
  obtain ⟨φ, hφ, he⟩ := exists_contracting_extension T f h
  refine ⟨φ, hφ, fun j => ?_⟩
  simpa [T, f, Pi.single_apply] using he (Pi.single j 1)

end SynchronousBinary.GrowthAnalysis
