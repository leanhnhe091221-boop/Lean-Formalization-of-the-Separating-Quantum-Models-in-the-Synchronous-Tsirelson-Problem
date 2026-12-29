import SynchronousBinary.Tsirelson.EmbeddingExtrema
import SynchronousBinary.Tsirelson.ThresholdFiveFlow
import SynchronousBinary.Tsirelson.ThresholdTransfer

/-! The unrestricted forms of the intermediate score comparisons.
Both prescribed zeros and the scalar-sum relation survive the change
of trace used to reduce to finite factors. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Threshold
open _root_.SynchronousBinary.Tsirelson.Word Filter Topology
open scoped ComplexOrder
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem PositionTransferFive.general {C : Fin 5 → Fin 5 → ℝ} {t : Fin 5 → ℝ}
    (h : PositionTransferFive C t) (h5 : E 5) : PositionTransfer C t := by
  intro m h₀ h₁ h₄ h₂ h₃ u f hf η hη he X r hs hz
  let Z : Set (Moments (Pos m)) := {Y | ∀ k : Fin (m 1+1), 0 < k.val →
    Y ⟨1,k⟩ ⟨1,k⟩ = 0}
  let S := {Y : Moments (Pos m) | MatrixApproximable Y} ∩ Z
  have hc : Continuous (posScore m C t f) := by unfold posScore; fun_prop
  have hl (a b : ℝ) (x y : Moments (Pos m)) :
      posScore m C t f (a • x + b • y) =
        a * posScore m C t f x + b * posScore m C t f y := by
    simp only [posScore,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_add_add_comm (a * _) _ (b * _),← Finset.sum_add_distrib]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  have step (Y : Moments (Pos m)) (s : NormalTracialRealization Y)
      (hfac : VonNeumannFactor.IsFactor s.algebra) (ha : AmplificationTest s.trace 5)
      (π : r.algebra.toStarSubalgebra →⋆ₐ[ℂ] s.algebra.toStarSubalgebra)
      (hp : ∀ i, s.projections i = π (r.projections i)) :
      ∃ W ∈ S, posScore m C t f W ≤ posScore m C t f Y := by
    have hs' : (∑ i, s.projections i) = (η:ℂ) • 1 := by
      simp only [hp,← map_sum,hs,map_smul,map_one]
    obtain ⟨W,hw,hw',hW⟩ := h m h₀ h₁ h₄ h₂ h₃ u f hf η hη he Y s hfac (.inl ha) hs'
      (fun k hk => by rw [hp,hz k hk,map_zero])
    exact ⟨W,⟨hw,hw'⟩,hW⟩
  obtain ⟨Y,⟨hy,hy'⟩,hY⟩ := Restricted.compare_under_E h5 _ hc hl X r S step
  exact ⟨Y,hy,hy',hY⟩

namespace Positions

theorem CoreTransferFive.general {C : Fin 5 → Fin 5 → ℝ} {t : Fin 5 → ℝ}
    (h : CoreTransferFive C t) (h5 : E 5) : CoreTransfer C t := by
  intro n hn b ℓ X r
  have hl (a d : ℝ) (x y : Moments (K n)) :
      core n C t b ℓ (a • x + d • y) =
        a * core n C t b ℓ x + d * core n C t b ℓ y := by
    have add (x y : Moments (K n)) : core n C t b ℓ (x+y) =
        core n C t b ℓ x + core n C t b ℓ y := by
      simp only [core,Pi.add_apply,mul_add,Finset.sum_add_distrib]
      abel
    have smul (a : ℝ) (x : Moments (K n)) : core n C t b ℓ (a • x) =
        a * core n C t b ℓ x := by
      simp only [core,Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
      simp only [mul_left_comm a]
    rw [add,smul,smul]
  exact Restricted.compare_under_E h5 _ (core_continuous n C t b ℓ) hl X r
    {Y | MatrixApproximable Y}
    (fun Z s hf ha _ _ => h n hn b ℓ Z s hf (.inl ha))

end Positions
end SynchronousBinary.Tsirelson.Threshold
