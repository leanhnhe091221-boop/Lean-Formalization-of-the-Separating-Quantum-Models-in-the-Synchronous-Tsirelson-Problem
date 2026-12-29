import SynchronousBinary.Tsirelson.WeightedBalanceMin
import Mathlib.Topology.Instances.Matrix

/-! Compactness of the simultaneous transformation and inverse on
sublevel sets of the penalized log-volume energy. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Balance
open Module Metric
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {I H : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H]

namespace Compact

omit [FiniteDimensional ℂ H] in
theorem continuous_normDet {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace X]
    (A : X → E →ₗ[ℂ] H) (h : ∀ v, Continuous (fun x => A x v)) :
    Continuous (fun x => (A x).normDet) := by
  let b := stdOrthonormalBasis ℂ E
  have hgram : Continuous (fun x => Matrix.gram ℂ (fun i => A x (b i))) := by
    apply continuous_matrix
    intro i j
    exact (h (b i)).inner (h (b j))
  have he (x : X) : ((A x).normDet ^ 2 : ℝ) =
      (Matrix.gram ℂ (fun i => A x (b i))).det.re := by
    rw [← (A x).normDet_sq_eq_det_gram b]
    rfl
  have hsq : Continuous (fun x => (A x).normDet ^ 2) := by
    simp_rw [he]
    exact Complex.continuous_re.comp hgram.matrix_det
  simpa only [Real.sqrt_sq (LinearMap.normDet_nonneg _)] using hsq.sqrt

abbrev Pair (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  (H →L[ℂ] H) × (H →L[ℂ] H)

def pair (g : H ≃ₗ[ℂ] H) : Pair H :=
  (g.toLinearMap.toContinuousLinearMap,g.symm.toLinearMap.toContinuousLinearMap)

theorem pair_closed : IsClosed (Set.range (pair (H := H))) := by
  have he : Set.range (pair (H := H)) =
      {p : Pair H | p.1.comp p.2 = 1} ∩ {p : Pair H | p.2.comp p.1 = 1} := by
    ext p
    constructor
    · rintro ⟨g,rfl⟩
      constructor
      · apply ContinuousLinearMap.ext; exact g.apply_symm_apply
      · apply ContinuousLinearMap.ext; exact g.symm_apply_apply
    · rintro ⟨h₁,h₂⟩
      let g : H ≃ₗ[ℂ] H := LinearEquiv.ofLinearMap p.1.toLinearMap p.2.toLinearMap
        (congrArg ContinuousLinearMap.toLinearMap h₁)
        (congrArg ContinuousLinearMap.toLinearMap h₂)
      exact ⟨g,rfl⟩
  rw [he]
  exact (isClosed_eq (continuous_fst.clm_comp continuous_snd) continuous_const).inter
    (isClosed_eq (continuous_snd.clm_comp continuous_fst) continuous_const)

def cost (w : I → ℝ) (V : I → Submodule ℂ H) (δ : ℝ) (p : Pair H) : ℝ :=
  ((∑ i, w i * Real.log (p.1.toLinearMap.comp (V i).subtype).normDet) -
    Real.log p.1.toLinearMap.normDet) + 6 * δ * Real.log (max 1 ‖p‖)

theorem cost_continuous (w : I → ℝ) (V : I → Submodule ℂ H) (δ : ℝ) (g : H ≃ₗ[ℂ] H) :
    ContinuousAt (cost w V δ) (pair g) := by
  have hg : g.toLinearMap.normDet ≠ 0 := (g.toLinearMap.normDet_ne_zero_tfae.out 4 0).mp
    g.injective
  have hg' (i : I) : (g.toLinearMap.comp (V i).subtype).normDet ≠ 0 :=
    ((g.toLinearMap.comp (V i).subtype).normDet_ne_zero_tfae.out 4 0).mp
      (g.injective.comp (V i).subtype_injective)
  unfold cost
  refine ContinuousAt.add (ContinuousAt.sub ?_ ?_) (continuousAt_const.mul ?_)
  · apply tendsto_finsetSum
    intro i _
    exact ((continuous_normDet (fun p : Pair H => p.1.toLinearMap.comp (V i).subtype)
      (fun _ => continuous_fst.clm_apply continuous_const)).continuousAt.log (hg' i)).tendsto.const_mul _
  · exact (continuous_normDet (fun p : Pair H => p.1.toLinearMap)
      (fun _ => continuous_fst.clm_apply continuous_const)).continuousAt.log hg
  · exact (continuous_const.max continuous_norm).continuousAt.log
      (ne_of_gt ((zero_lt_one' ℝ).trans_le (le_max_left _ _)))

end Compact
open Compact

theorem exists_minimum (w : I → ℝ) (V : I → Submodule ℂ H) (δ : ℝ) (hδ : 0 < δ)
    (C : ℝ) (hC : ∀ g : H ≃ₗ[ℂ] H, C - 4 * δ * radius g ≤ energy w V g) :
    ∃ g : H ≃ₗ[ℂ] H, ∀ f : H ≃ₗ[ℂ] H,
      energy w V g + 6 * δ * radius g ≤ energy w V f + 6 * δ * radius f := by
  let : ProperSpace (Pair H) := FiniteDimensional.proper ℂ _
  let F := cost w V δ
  let idH := LinearEquiv.refl ℂ H
  let R := (F (pair idH) - C) / (2 * δ)
  let S := closedBall (0 : Pair H) (Real.exp R) ∩ Set.range (pair (H := H))
  have hc : IsCompact S := (isCompact_closedBall _ _).inter_right pair_closed
  have he (g : H ≃ₗ[ℂ] H) : F (pair g) = energy w V g + 6 * δ * radius g := rfl
  have mem (g : H ≃ₗ[ℂ] H) (h : F (pair g) ≤ F (pair idH)) : pair g ∈ S := by
    refine ⟨?_,g,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    apply le_trans (le_max_right (1 : ℝ) _)
    apply (Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mp
    change radius g ≤ R
    rw [he] at h
    apply (le_div_iff₀ (by positivity : 0 < 2 * δ)).mpr
    linarith [hC g]
  have idmem := mem idH le_rfl
  have hcont : ContinuousOn F S := by
    intro p hp
    obtain ⟨g,rfl⟩ := hp.2
    exact (cost_continuous w V δ g).continuousWithinAt
  obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn ⟨_,idmem⟩ hcont
  obtain ⟨g,rfl⟩ := hp.2
  refine ⟨g,fun f => ?_⟩
  rw [← he,← he]
  rcases le_total (F (pair f)) (F (pair idH)) with h|h
  · exact hmin (mem f h)
  · exact (hmin idmem).trans h

end SynchronousBinary.Tsirelson.Weighted.Balance
