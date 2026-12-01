import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! Dimension-controlled coordinates for the tensor norm estimate in the
subexponential growth criterion. The basis is obtained by maximizing a
determinant on the product of closed unit balls. -/
noncomputable section
namespace SynchronousBinary.GrowthAnalysis
open Module Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem exists_unit_basis_coordinates :
    ∃ b : Basis (Fin (Module.finrank ℂ E)) ℂ E,
      (∀ i, ‖b i‖ ≤ 1) ∧ ∀ i x, ‖b.repr x i‖ ≤ ‖x‖ := by
  classical
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let b := Module.finBasis ℂ E
  let S : Set (Fin (Module.finrank ℂ E) → E) := {v | ∀ i, ‖v i‖ ≤ 1}
  have hS : IsCompact S := by
    simpa only [S, mem_closedBall_zero_iff] using
      isCompact_pi_infinite (fun _ : Fin (Module.finrank ℂ E) => isCompact_closedBall (0 : E) 1)
  let v₀ : Fin (Module.finrank ℂ E) → E := fun i => (‖b i‖⁻¹ : ℂ) • b i
  have hv₀ : v₀ ∈ S := by
    intro i
    exact (norm_smul_inv_norm (b.ne_zero i)).le
  have hd₀ : b.det v₀ ≠ 0 := by
    rw [show v₀ = fun i => (‖b i‖⁻¹ : ℂ) • b i from rfl, b.det.map_smul_univ, b.det_self]
    simp only [smul_eq_mul, mul_one]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (b.ne_zero i)))
  have hcont : Continuous (fun v => ‖b.det v‖) := by
    simpa only [Basis.det_apply] using b.continuous_toMatrix.matrix_det.norm
  obtain ⟨v,hv,hmax⟩ := hS.exists_isMaxOn ⟨v₀,hv₀⟩ hcont.continuousOn
  have hd : b.det v ≠ 0 := by
    have h := hmax hv₀
    exact norm_ne_zero_iff.mp (ne_of_gt ((norm_pos_iff.mpr hd₀).trans_le h))
  have hb := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hd)
  let e : Basis (Fin (Module.finrank ℂ E)) ℂ E := Basis.mk hb.1 hb.2.ge
  refine ⟨e, ?_, ?_⟩
  · intro i
    simpa only [e, Basis.coe_mk] using hv i
  · intro i x
    have hball : ∀ z ∈ closedBall (0 : E) 1, ‖e.coord i z‖ ≤ 1 := by
      intro z hz
      have hu : Function.update v i z ∈ S := by
        intro j
        by_cases hji : j=i
        · subst j
          simpa using (mem_closedBall_zero_iff.mp hz)
        · simpa [Function.update_of_ne hji] using hv j
      have hm : ‖b.det (Function.update v i z)‖ ≤ ‖b.det v‖ := hmax hu
      have he := congrArg (fun L : E →ₗ[ℂ] ℂ => L z)
        (b.det_smul_mk_coord_eq_det_update hb.1 hb.2.ge i)
      change b.det v * e.coord i z = b.det (Function.update v i z) at he
      rw [← he, norm_mul] at hm
      exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hd)).mp (by simpa [mul_comm] using hm)
    simpa only [one_div, div_one, one_mul, Basis.coord_apply] using
      (e.coord i).bound_of_ball_bound' (by norm_num : (0 : ℝ)<1) 1 hball x

end SynchronousBinary.GrowthAnalysis
